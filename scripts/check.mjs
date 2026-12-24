#!/usr/bin/env node
// 제출 전 점검: HWPX(또는 kordoc이 만든 .md)를 읽어 메모·빈칸·숫자 불일치 후보를 찾는다.
// 읽기 전용. 외부 패키지와 네트워크를 쓰지 않는다. 원본 문서는 수정하지 않는다.
//   node check.mjs 문서.hwpx [--out 보고서.md] [--text 본문.txt]
import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';

// ── ZIP / XML ───────────────────────────────────────────────
function readZip(buf) {
  let e = buf.length - 22;
  while (e >= 0 && buf.readUInt32LE(e) !== 0x06054b50) e--;
  if (e < 0) throw new Error('HWPX(ZIP) 파일이 아닙니다. 암호가 걸렸거나 .hwp일 수 있습니다.');
  const files = new Map();
  let p = buf.readUInt32LE(e + 16);
  for (let i = 0, n = buf.readUInt16LE(e + 10); i < n; i++) {
    const method = buf.readUInt16LE(p + 10), size = buf.readUInt32LE(p + 20);
    const nl = buf.readUInt16LE(p + 28), xl = buf.readUInt16LE(p + 30), cl = buf.readUInt16LE(p + 32);
    const off = buf.readUInt32LE(p + 42), name = buf.toString('utf8', p + 46, p + 46 + nl);
    files.set(name, () => {
      const s = off + 30 + buf.readUInt16LE(off + 26) + buf.readUInt16LE(off + 28);
      const d = buf.subarray(s, s + size);
      return (method === 0 ? d : zlib.inflateRawSync(d)).toString('utf8');
    });
    p += 46 + nl + xl + cl;
  }
  return files;
}

const decode = s => s.replace(/&(#x[\da-f]+|#\d+|lt|gt|amp|quot|apos);/gi, (_, k) =>
  k[0] === '#' ? String.fromCodePoint(/^#x/i.test(k) ? parseInt(k.slice(2), 16) : +k.slice(1))
    : { lt: '<', gt: '>', amp: '&', quot: '"', apos: "'" }[k.toLowerCase()]);

function parseXml(x) {
  const root = { tag: '#root', a: {}, c: [] }, st = [root];
  const re = /<(\/?)([\w:.-]+)((?:\s+[\w:.-]+\s*=\s*(?:"[^"]*"|'[^']*'))*)\s*(\/?)>|<[?!][^>]*>|([^<]+)/g;
  for (let m; (m = re.exec(x));) {
    if (m[5] !== undefined) st.at(-1).c.push(decode(m[5]));
    else if (m[2]) {
      if (m[1]) { if (st.length > 1) st.pop(); continue; }
      const a = {};
      for (const t of m[3].matchAll(/([\w:.-]+)\s*=\s*(?:"([^"]*)"|'([^']*)')/g)) a[t[1]] = decode(t[2] ?? t[3]);
      const n = { tag: m[2].replace(/^.*:/, ''), a, c: [] };
      st.at(-1).c.push(n);
      if (!m[4]) st.push(n);
    }
  }
  return root;
}
const kids = (n, tag) => n.c.filter(k => k.tag === tag);
const find = (n, tag) => { for (const k of n.c) if (k.tag) { if (k.tag === tag) return k; const r = find(k, tag); if (r) return r; } return null; };
const clean = s => s.replace(/[\u00a0\u2007\u3000]/g, ' ').replace(/[ \t]+/g, ' ').trim();
const squash = s => s.replace(/\s+/g, '');
const cut = (s, n = 90) => { s = clean(s.replace(/\n/g, ' ')); return s.length > n ? s.slice(0, n) + '…' : s; };

// ── 문서 → 문단·표·메모 ────────────────────────────────────
const doc = { paras: [], tables: [], memos: [], tracked: 0, red: [], blocks: [], sums: 0, dates: 0 };
let heading = '';

function readHwpx(file) {
  const z = readZip(fs.readFileSync(file));
  const redIds = new Set();
  const hx = z.get('Contents/header.xml')?.() ?? '';
  for (const m of hx.matchAll(/<hh:charPr\b[^>]*>/g)) {
    const id = /\bid="(\d+)"/.exec(m[0])?.[1], c = /textColor="#([\dA-Fa-f]{6})"/.exec(m[0])?.[1];
    if (!c) continue;
    const [r, g, b] = [0, 2, 4].map(i => parseInt(c.slice(i, i + 2), 16));
    if (r >= 200 && g <= 60 && b <= 60) redIds.add(id);
  }
  const secs = [...z.keys()].filter(k => /^Contents\/section\d+\.xml$/.test(k)).sort((a, b) => +a.match(/\d+/)[0] - +b.match(/\d+/)[0]);
  if (!secs.length) throw new Error('본문(section)을 찾지 못했습니다. 배포용·암호 문서일 수 있습니다.');
  const active = new Map();
  const plain = n => typeof n === 'string' ? '' : n.tag === 't' ? n.c.map(k => typeof k === 'string' ? k : ' ').join('') : n.c.map(plain).join(n.tag === 'subList' ? '\n' : '');

  function para(p, where) {
    let text = '';
    const add = (s, red) => {
      text += s;
      for (const m of active.values()) m.anchor += s;
      if (red && s.trim()) doc.red.push({ text: s, where: { ...where, heading } });
    };
    const inner = [];
    const walk = (n, red) => {
      for (const k of n.c) {
        if (typeof k === 'string') { if (n.tag === 't') add(k, red); continue; }
        if (k.tag === 'linesegarray') continue;
        if (k.tag === 'fieldBegin' && k.a.type === 'MEMO') {
          const par = {};
          const pr = find(k, 'parameters');
          if (pr) for (const s of pr.c) if (s.tag) par[s.a.name] = s.c.filter(v => typeof v === 'string').join('');
          const sub = find(k, 'subList');
          const memo = { text: sub ? kids(sub, 'p').map(plain).join('\n').trim() : '', anchor: '', author: par.Author ?? '', date: (par.CreateDateTime ?? '').slice(0, 10), where: { ...where, heading } };
          doc.memos.push(memo); active.set(k.a.id, memo); continue;
        }
        if (k.tag === 'fieldBegin') continue;
        if (k.tag === 'fieldEnd') { active.delete(k.a.beginIDRef); continue; }
        if (/^(insertBegin|deleteBegin)$/.test(k.tag)) { doc.tracked++; continue; }
        if (k.tag === 'lineBreak') { add('\n'); continue; }
        if (/^(tab|nbSpace|fwSpace)$/.test(k.tag)) { add(' '); continue; }
        if (k.tag === 'tbl') { inner.push(() => table(k)); continue; }
        if (k.tag === 'subList') { inner.push(() => kids(k, 'p').forEach(q => para(q, where))); continue; }
        walk(k, k.tag === 'run' ? redIds.has(k.a.charPrIDRef) : red);
      }
    };
    walk(p, false);
    const t = clean(text);
    if (t) emit(t, where);
    inner.forEach(f => f());
    return t;
  }
  function table(t) {
    const T = { no: doc.tables.length + 1, cells: [], heading, before: lastBody() };
    doc.tables.push(T); doc.blocks.push({ table: T });
    for (const tr of kids(t, 'tr')) for (const tc of kids(tr, 'tc')) {
      const ad = kids(tc, 'cellAddr')[0]?.a ?? {}, sp = kids(tc, 'cellSpan')[0]?.a ?? {};
      const cell = { r: +ad.rowAddr || 0, c: +ad.colAddr || 0, rs: +sp.rowSpan || 1, cs: +sp.colSpan || 1, nested: false };
      cell.nested = !!find(tc, 'tbl') || !!find(tc, 'pic');
      const sub = kids(tc, 'subList')[0];
      T.cells.push(cell);
      cell.text = sub ? kids(sub, 'p').map(q => para(q, { table: T.no, r: cell.r, c: cell.c })).filter(Boolean).join('\n') : '';
    }
  }
  for (const s of secs) for (const p of kids(parseXml(z.get(s)()).c.find(k => k.tag), 'p')) para(p, {});
}

const lastBody = () => { for (let i = doc.paras.length - 1; i >= 0 && i > doc.paras.length - 40; i--) if (!doc.paras[i].where.table) return doc.paras[i].text; return ''; };
function emit(text, where) {
  if (!where.table && text.length <= 60 && /^(\[|<|〈|【|□|■|◎|#|[ⅠⅡⅢⅣⅤⅥⅦⅧⅨⅩ]|\d{1,2}[.)]|[가-하][.)]|제\s?\d+\s?[장절]|붙임|별첨|참고)/.test(text)) heading = text.replace(/^#+\s*/, '');
  const p = { text, where: { ...where, heading } };
  doc.paras.push(p); doc.blocks.push(p);
}

function readMd(file) {
  const src = fs.readFileSync(file, 'utf8').replace(/^\uFEFF/, '');
  const strip = s => clean(decode(s.replace(/<br\s*\/?>/gi, '\n').replace(/<[^>]+>/g, '').replace(/\*\*/g, '').replace(/\\([~|*_])/g, '$1')));
  const open = () => { const T = { no: doc.tables.length + 1, cells: [], heading, before: lastBody() }; doc.tables.push(T); doc.blocks.push({ table: T }); return T; };
  const put = (T, r, c, rs, cs, raw) => { const text = strip(raw); T.cells.push({ r, c, rs, cs, text, nested: /<table|!\[/.test(raw) }); if (text) emit(text, { table: T.no, r, c }); };
  for (const part of src.split(/(<table[\s\S]*?<\/table>)/i)) {
    if (/^<table/i.test(part)) {
      const T = open(), used = new Set(); let r = 0;
      for (const tr of part.matchAll(/<tr[^>]*>([\s\S]*?)<\/tr>/gi)) {
        let c = 0;
        for (const td of tr[1].matchAll(/<t[dh]([^>]*)>([\s\S]*?)<\/t[dh]>/gi)) {
          const rs = +(/rowspan="?(\d+)/i.exec(td[1])?.[1] ?? 1), cs = +(/colspan="?(\d+)/i.exec(td[1])?.[1] ?? 1);
          while (used.has(`${r},${c}`)) c++;
          for (let i = 0; i < rs; i++) for (let j = 0; j < cs; j++) used.add(`${r + i},${c + j}`);
          put(T, r, c, rs, cs, td[2]); c += cs;
        }
        r++;
      }
      continue;
    }
    let T = null, r = 0;
    for (const line of part.split(/\r?\n/)) {
      if (/^\s*\|.*\|\s*$/.test(line)) {
        if (/^\s*\|[\s:|-]+\|\s*$/.test(line)) continue;
        if (!T) { T = open(); r = 0; }
        line.trim().slice(1, -1).split(/(?<!\\)\|/).forEach((v, c) => put(T, r, c, 1, 1, v)); r++;
      } else { T = null; const t = strip(line); if (t) emit(t, {}); }
    }
  }
}

// ── 위치 설명 ───────────────────────────────────────────────
function loc(w) {
  let s = w.heading ? `「${cut(w.heading, 40)}」` : '문서 앞부분';
  if (w.table) {
    const T = doc.tables[w.table - 1], first = T.cells.find(k => k.r <= w.r && w.r < k.r + k.rs && k.text && k.c !== w.c);
    s += ` 표${w.table} ${w.r + 1}행${first ? `(${cut(first.text, 20)})` : ''}`;
  }
  return s;
}

const out = { memo: [], left: [], blank: [], num: [], cross: [], red: [], date: [], order: [], word: [], abbr: [] };
const seen = new Set();
const push = (k, where, what, why) => { const id = k + why + what + (where.table ?? '') + (where.r ?? '') + (where.c ?? '') + where.heading; if (!seen.has(id)) { seen.add(id); out[k].push({ where: loc(where), what: cut(what, 170), why }); } };

// ── 1. 메모·작업용 문구 ─────────────────────────────────────
const LEFT = [
  [/확인\s?(필요|요망|바람|부탁|해\s?주세요|요청드)/, '확인 요청 문구'],
  [/(수정|보완|추가|작성|삭제|협의|검토|기재|입력)\s?(부탁|요망|바랍니다|해\s?주세요|필요함?$)/, '작업 요청 문구'],
  [/(재송부|추후\s?(작성|기재|수정|보완|입력)|수정\s?예정|작성\s?(중|예정)|업데이트\s?예정)/, '미완료 표시'],
  [/(TODO|FIXME|XXX|\?\?+|\(임시\)|\(미정\)|\(초안\)|\[초안\])/i, '임시 표시'],
  [/\(([A-Z]{2,6}|담당자?|팀장|본부|[가-힣]{1,8}(시|군|구|도|청|팀|과|부|실|센터|재단|공사|협회))\)\s?(완료|확인|작성)/, '작업 분담 표시'],
];
const GUIDE = /^(※|\*|☞|예\)|<예시|\(예시|작성\s?(요령|예시|방법))/;

function checkLeftovers() {
  for (const m of doc.memos) out.memo.push({ where: loc(m.where), what: cut(m.text || '(빈 메모)', 220), why: m.anchor.trim() ? `"${cut(m.anchor, 60)}"에 달림` : '연결된 문구 없음', date: m.date });
  for (const p of doc.paras) for (const [re, why] of LEFT) if (re.test(p.text)) { push('left', p.where, p.text, GUIDE.test(p.text) ? `${why} (양식 안내문일 수 있음)` : why); break; }
  for (const p of doc.paras) if (/^(<|〈|\[|\()?\s*(작성\s?(요령|예시|방법)|예시\))/.test(p.text)) push('left', p.where, p.text, '양식의 작성 안내가 남아 있음');
  let prev = null;
  for (const r of doc.red) {
    const key = JSON.stringify(r.where);
    if (prev && prev.key === key) { prev.text += r.text; continue; }
    if (prev) out.red.push(prev);
    prev = { key, text: r.text, where: r.where };
  }
  if (prev) out.red.push(prev);
}

// ── 2. 빈칸·자리표시 ────────────────────────────────────────
const HOLD = [
  [/(?<![\d,.:])0{2,}\s?(건|명|개사?|개소|회|원|천원|백만원|%|팀|일)/, '숫자 자리표시(00)'],
  [/[○◯〇]{2,}|(?<![A-Za-z])O{2,}(?![A-Za-z])|(?<![A-Za-z])X{2,}(?![A-Za-z])/, '○○ 자리표시'],
  [/_{3,}|\[\s*\]\s*(㎡|m|km|명|건|개|석|실|원|천원|백만원|%|월|일)|\(\s+\)\s*(㎡|명|건|개|석|실|원|천원|백만원|%)/, '밑줄·괄호 빈칸'],
  [/\[(기관명|사업명|성명|담당자|날짜|부서명?|금액)\]/, '항목 이름만 있는 자리표시'],
  [/\.{4,}|…{2,}/, '말줄임 자리표시'],
  [/(\d{4}|20\s*)\s*[년.]\s*(\d{0,2})\s*월?\s+일(?!\s*[가-힣])|\d{4}\s*년\s+월(\s|$)/, '날짜 미기재'],
  [/(사진|이미지|그림|도표)\s?(삽입|첨부\s?예정|넣기)/, '이미지 미삽입'],
];
const FIELD = /^(성명|이름|전화|전화번호|사무실전화|휴대전화|휴대폰|이메일|e-?mail|연락처|담당자|책임자|부서명?|직위|직급|주소|소재지|대표자|사업자등록번호|기관명|사업명|사업기간|사업비|제출일자?|작성일|일시|장소|목적|내용|결과)$/i;

function checkBlanks() {
  for (const p of doc.paras) for (const [re, why] of HOLD) if (re.test(p.text)) { push('blank', p.where, p.text, why); break; }
  for (const T of doc.tables) {
    const rows = Math.max(0, ...T.cells.map(c => c.r + c.rs)), cols = Math.max(0, ...T.cells.map(c => c.c + c.cs));
    if (rows < 2 || cols < 2) continue;
    for (const c of T.cells) {
      if (c.text || c.nested) continue;
      const left = T.cells.find(k => k.c + k.cs === c.c && k.r <= c.r && c.r < k.r + k.rs);
      if (left && FIELD.test(squash(left.text).replace(/[():]/g, ''))) push('blank', { table: T.no, r: c.r, c: c.c, heading: T.heading }, `"${cut(left.text, 30)}" 오른쪽 칸이 비어 있음`, '필수 항목 빈칸');
    }
    // 내용이 있는 표에서 통째로 빈 행, 채워진 열에 뚫린 한두 칸
    for (let r = 1; r < rows; r++) {
      const row = T.cells.filter(k => k.r === r);
      if (row.length >= 3 && row.every(k => !k.text && !k.nested) && T.cells.filter(k => k.text).length >= 6) push('blank', { table: T.no, r, c: -1, heading: T.heading }, `${r + 1}행 전체가 비어 있음`, '빈 행');
    }
    for (let c = 0; c < cols; c++) {
      const col = T.cells.filter(k => k.c === c && k.cs === 1 && k.r > 0), empty = col.filter(k => !k.text && !k.nested);
      if (col.length >= 5 && empty.length && empty.length <= 2) {
        const head = T.cells.find(k => k.r === 0 && k.c <= c && c < k.c + k.cs)?.text ?? '';
        if (/비고|참고|^\d{1,2}월$|택일/.test(squash(head))) continue;
        for (const k of empty) if (!T.cells.some(q => q.r === k.r && level(q.text)) && T.cells.filter(q => q.r === k.r && q.text).length >= 2) push('blank', { table: T.no, r: k.r, c, heading: T.heading }, `"${cut(head, 25) || `${c + 1}열`}" 열에서 이 칸만 비어 있음`, '일부 빈칸');
      }
    }
  }
}

// ── 3. 숫자 ─────────────────────────────────────────────────
const num = s => {
  const m = /^([△▲▽-]?)\s*([\d,]+(?:\.\d+)?)\s*(원|천원|백만원|억원|건|명|개|회|개소|개사|개국|일|점|부)?$/.exec(clean(s));
  return m && /\d/.test(m[2]) ? (m[1] ? -1 : 1) * parseFloat(m[2].replace(/,/g, '')) : null;
};
const pct = s => { const m = /^([\d,]+(?:\.\d+)?)\s*%$/.exec(clean(s)); return m ? parseFloat(m[1].replace(/,/g, '')) : null; };
const level = s => { const t = squash(s).replace(/\(.*?\)/g, ''); return /^목계$/.test(t) ? 1 : /^소계$/.test(t) ? 2 : /^(중계)$/.test(t) ? 3 : /^(합계|총계|계|총합계|누계)$/.test(t) ? 4 : 0; };
const f = n => (Math.round(n * 100) / 100).toLocaleString('en-US');
const near = (a, b) => Math.abs(a - b) <= Math.max(0.011, Math.abs(a) >= 1000 ? 1 : 0.011);

function checkNumbers() {
  for (const T of doc.tables) {
    const rows = Math.max(0, ...T.cells.map(c => c.r + c.rs)), cols = Math.max(0, ...T.cells.map(c => c.c + c.cs));
    const W = (r, c) => ({ table: T.no, r, c, heading: T.heading });
    const at = (r, c) => T.cells.find(k => k.r === r && k.c === c);
    const lv = Array.from({ length: rows }, (_, r) => Math.max(0, ...T.cells.filter(k => k.r === r && k.text).slice(0, 3).map(k => T.cells.some(q => q.r < r && q.c === k.c) || k.c === 0 ? level(k.text) : 0)));
    // 세로 합계: 합계 행이 아래에 있거나 맨 위에 있는 두 형태
    for (let r = 0; r < rows; r++) if (lv[r]) for (let c = 1; c < cols; c++) {
      const tot = at(r, c) && num(at(r, c).text); if (tot === null || tot === undefined) continue;
      const wide = at(r, c).cs;
      const spanAt = (from, to, cc) => {
        const items = [], subs = {};
        for (let i = from; i < to; i++) { const k = at(i, cc), v = k ? num(k.text) : null; if (v === null) continue; if (lv[i]) (subs[lv[i]] ??= []).push(v); else items.push(v); }
        return [items, ...Object.values(subs)].filter(a => a.length);
      };
      const span = (from, to) => Array.from({ length: wide }, (_, i) => spanAt(from, to, c + i)).flat();
      let s = r - 1; while (s >= 0 && lv[s] < lv[r]) s--;
      let sets = span(s + 1, r);
      if (!sets.length) { let e = r + 1; while (e < rows && lv[e] < lv[r]) e++; sets = span(r + 1, e); }
      const whole = span(0, r);
      const sum = a => a.reduce((x, y) => x + y, 0);
      if (!sets.length || sets[0].length < 2) continue;
      doc.sums++;
      if ([...sets, ...whole].some(a => near(sum(a), tot))) continue;
      push('num', W(r, c), `${cut(T.cells.find(k => k.r === r && level(k.text))?.text ?? '합계', 10)} ${f(tot)} ≠ 항목 합 ${f(sum(sets[0]))} (차이 ${f(tot - sum(sets[0]))}, 항목 ${sets[0].length}개)`, `${c + 1}열 합계 불일치`);
    }
    // 가로 합계와 비율
    for (let h = 0; h < Math.min(3, rows); h++) {
      const heads = T.cells.filter(k => k.r === h && k.text);
      for (const H of heads) if (H.c > 0 && H.cs === 1 && level(H.text)) {
        const next = Math.min(cols, ...heads.filter(k => k.c > H.c && level(k.text)).map(k => k.c));
        for (let r = h + H.rs; r < rows; r++) {
          const tot = at(r, H.c) && num(at(r, H.c).text); if (tot === null || tot === undefined) continue;
          const v = []; for (let c = H.c + 1; c < next; c++) { const n = at(r, c) && num(at(r, c).text); if (n !== null && n !== undefined) v.push(n); }
          if (v.length < 2) { const w = []; for (let c = 1; c < H.c; c++) { const n = at(r, c) && num(at(r, c).text); if (n !== null && n !== undefined) w.push(n); } if (w.length >= 2) v.push(...(v.length ? [] : w)); }
          if (v.length < 2) continue;
          doc.sums++;
          let acc = 0; const ok = v.some((n, i) => { acc += n; return i > 0 && near(acc, tot); }) || v.some(n => near(n, tot));
          if (!ok) push('num', W(r, H.c), `계 ${f(tot)} ≠ 옆 칸 합 ${f(v.reduce((x, y) => x + y, 0))} (${v.map(f).join(' + ')})`, '가로 합계 불일치');
        }
      }
      const col = re => heads.find(k => re.test(squash(k.text)))?.c;
      for (const [a, b, p, name] of [[/^(목표|목표치|목표값|계획)/, /^(실적|실적치|달성|결과)(?!률|율)/, /(달성률|달성율)/, '달성률'], [/^(예산|예산액|교부액|사업비)/, /^(집행|집행액|지출액)(?!률|율)/, /(집행률|집행율)/, '집행률']]) {
        const [ca, cb, cp] = [col(a), col(b), col(p)]; if ([ca, cb, cp].includes(undefined)) continue;
        for (let r = h + 1; r < rows; r++) {
          const x = at(r, ca) && num(at(r, ca).text), y = at(r, cb) && num(at(r, cb).text), q = at(r, cp) && (pct(at(r, cp).text) ?? num(at(r, cp).text));
          if (x > 0 && typeof y === 'number' && typeof q === 'number' && Math.abs(y / x * 100 - q) > 1) push('num', W(r, cp), `${name} ${q}% ↔ 계산값 ${f(y / x * 100)}% (${f(y)} ÷ ${f(x)})`, `${name} 계산 불일치`);
        }
      }
    }
    // 제목의 (N건)과 표의 연번 개수
    const m = /\(\s*([\d,]+)\s*(건|명|개사|개소|개|회)\s*\)/.exec(T.before);
    const idc = T.cells.find(k => k.r === 0 && /^(연번|번호|순번|no\.?)$/i.test(squash(k.text)));
    if (m && idc) {
      const ids = T.cells.filter(k => k.c === idc.c && k.r > 0 && /^\d+$/.test(squash(k.text)));
      const hollow = ids.filter(k => !T.cells.some(q => q.r === k.r && q !== k && (q.text || q.nested)));
      for (const k of hollow) push('blank', W(k.r, k.c), `연번 ${k.text}만 있고 내용이 비어 있음`, '빈 목록 행');
      const n = ids.length - hollow.length;
      if (n && n !== +m[1].replace(/,/g, '')) push('num', W(0, idc.c), `제목 "${cut(T.before, 60)}" ↔ 표 목록 ${n}개`, '목록 개수 불일치');
    }
  }
  // 문장 속 비율: "100백만원 교부, 95백만원 집행(집행률 95%)"
  const joined = doc.paras.map(p => p.text);
  doc.paras.forEach((p, i) => {
    const r = /집행[률율]\s*:?\s*([\d.]+)\s*%/.exec(p.text); if (!r) return;
    const same = i > 0 && doc.paras[i - 1].where.table === p.where.table && doc.paras[i - 1].where.r === p.where.r;
    const t = (same ? joined[i - 1] + ' ' : '') + p.text;
    const v = [...t.matchAll(/([\d,]+(?:\.\d+)?)\s*(백만원|천원|원)/g)].map(x => [+x[1].replace(/,/g, ''), x[2]]);
    if (v.length === 2 && v[0][1] === v[1][1]) { const [lo, hi] = [v[0][0], v[1][0]].sort((a, b) => a - b); if (hi && Math.abs(lo / hi * 100 - +r[1]) > 0.1) push('num', p.where, `집행률 ${r[1]}% ↔ 계산값 ${f(lo / hi * 100)}%`, '문장 속 비율 불일치'); }
  });
}

// ── 4. 같은 항목의 다른 숫자(사람·AI가 문맥으로 판단할 후보) ─
function checkCross() {
  const g = new Map();
  const STOP = /^(총|약|각|연|등|및|최대|최소|이상|이하|기준|내외|전체|참가|규모|개최|운영|상담|계|합계|소계|제|년|월|구축|표본|설치|배치|도입|조성|확보|[A-Za-z])$/;
  for (const p of doc.paras) for (const m of p.text.matchAll(/((?:[가-힣A-Za-z·]+\s){0,2}[가-힣A-Za-z·]{2,})\s*[:(]?\s*(?:총|약)?\s*(\d[\d,]*(?:\.\d+)?)\s*(건|명|개사|개소|개국|개|회|대|석|실|백만원|천원)(?![가-힣]*당)(?!년|월|(?<=[대석실])[가-힣])/g)) {
    const w = clean(m[1]).split(' ').map(x => x.replace(/^·+|·+$/g, '')).filter(x => x && !STOP.test(x)); if (!w.length) continue;
    const last = /^(개|개소|대|석|실|면)$/.test(m[3]) ? w.at(-1) : w.slice(-2).join(' '); /* 시설·장비는 앞 수식어가 달라도 비교 */
    if (last.length < 3 || /^(외국인|내국인|참가자|참석자|관계자|관람객|방문객)$/.test(last)) continue;
    const key = squash(last) + '|' + m[3], val = m[2].replace(/,/g, '');
    if (!g.has(key)) g.set(key, { label: last, unit: m[3], v: new Map() });
    const e = g.get(key); if (!e.v.has(val)) e.v.set(val, { where: loc(p.where), text: cut(p.text, 80) });
  }
  for (const e of g.values()) if (e.v.size >= 2 && e.v.size <= 4 && ![...e.v.values()].some(x => [...e.v.keys()].every(v => x.text.replace(/,/g, '').includes(v + e.unit)))) out.cross.push(e);
}

// ── 5. 날짜와 요일 ──────────────────────────────────────────
function checkDates() {
  const DAY = '일월화수목금토', fix = y => +y.replace(/\D/g, '') + (y.replace(/\D/g, '').length === 2 ? 2000 : 0);
  const years = new Set(); for (const p of doc.paras) for (const m of p.text.matchAll(/(?<!\d)(20[2-4]\d)(?!\d)/g)) years.add(+m[1]);
  const wd = (y, m, d) => { const t = new Date(Date.UTC(y, m - 1, d)); return t.getUTCMonth() === m - 1 && t.getUTCDate() === d ? DAY[t.getUTCDay()] : null; };
  for (const p of doc.paras) {
    let y = null, mo = null;
    for (const m of p.text.matchAll(/(?<![\d.,])(?:(?:(20\d{2}|[‘'’`]?\d{2})\s*[.년]\s*)?(\d{1,2})\s*[.월\/]\s*)?(\d{1,2})\s*[.일]?\s*\(\s*([월화수목금토일])(?:요일)?\s*[),~·]/g)) {
      if (m[1]) y = fix(m[1]); if (m[2]) mo = +m[2];
      const d = +m[3]; if (!mo || mo > 12 || !d || d > 31) continue;
      const cand = y ? [y] : [...years]; if (!cand.length) continue;
      doc.dates++;
      const real = cand.map(v => [v, wd(v, mo, d)]);
      if (real.some(r => r[1] === m[4])) continue;
      push('date', p.where, p.text, `${mo}월 ${d}일(${m[4]}) ↔ 달력: ${real.slice(0, 4).map(([v, w]) => `${v}년은 ${w ? w + '요일' : '없는 날짜'}`).join(', ')}`);
    }
  }
}

// ── 6. 제목 번호 중복·건너뜀 ────────────────────────────────
function checkOrder() {
  const RO = 'ⅠⅡⅢⅣⅤⅥⅦⅧⅨⅩⅪⅫ', GA = '가나다라마바사아자차카타파하';
  const LV = [[/^제\s?(\d+)\s?장/, x => +x], [/^([Ⅰ-Ⅻ])\s*[.\s]/, x => RO.indexOf(x) + 1], [/^(\d{1,2})\.\s+(?=[^\d\s])/, x => +x], [/^\d{1,2}\.(\d{1,2})\.?\s+(?=[^\d\s])/, x => +x], [/^([가-하])\.\s/, x => GA.indexOf(x) + 1]];
  const last = [];
  for (const p of doc.paras) {
    if (p.where.table) continue;
    if (/^[□■◎○◦❍●▪<〈【\[]/.test(p.text)) { last.length = Math.min(last.length, 2); continue; }
    const i = LV.findIndex(([re]) => re.test(p.text)); if (i < 0 || p.text.length > 70) continue;
    const n = LV[i][1](LV[i][0].exec(p.text)[1]), was = last[i]; if (!n) continue;
    if (was && n > 1 && n === was.n && p.text !== was.t) push('order', p.where, p.text, `번호 중복 (앞 제목: "${cut(was.t, 40)}")`);
    else if (was && n > was.n + 1) push('order', p.where, p.text, `번호 건너뜀 (앞 제목: "${cut(was.t, 40)}")`);
    last.length = i; last[i] = { n, t: p.text };
  }
}

// ── 7. 문구·약어(참고) ──────────────────────────────────────
const WORD = [
  [/(이|가|은|는|에|에서|단순한|단순히)?\s?[가-힣]+(이|가)?\s?아(니라|닌)\s/, '"~이 아니라/아닌" 부정 대비'],
  [/(단순(한|히)|그\s?이상|(을|를)\s넘어(서)?[\s,])/, '"~을 넘어" 식 수사'],
  [/(여정|패러다임|시너지|게임\s?체인저|청사진|초석|마중물|DNA|심장부|담아내|녹여내|빚어|수놓)/, '비유·유행어'],
  [/(완벽(한|히|하게)?|압도적|획기적|혁신적인|독보적|극대화|탁월한|최적의)/, '과장·근거 없는 수식'],
];
const COMMON = new Set('AI IT CEO PDF PPT URL USB TV VIP QR OK SNS KTX GTX SRT LED PC FAX TEL MOU CD DVD HWP'.split(' '));
function checkWords() {
  for (const p of doc.paras) for (const [re, why] of WORD) { const m = re.exec(p.text); if (m) { out.word.push({ where: loc(p.where), what: cut(p.text.slice(Math.max(0, m.index - 25), m.index + 55), 90), why }); break; } }
  const all = doc.paras.map(p => p.text).join('\n'), n = new Map();
  for (const m of all.matchAll(/(?<![A-Za-z0-9@.\/_-])[A-Z][A-Z&]{1,7}(?![A-Za-z0-9@_])/g)) n.set(m[0], (n.get(m[0]) ?? 0) + 1);
  for (const [a, c] of n) {
    if (COMMON.has(a) || !new RegExp(`(?<![A-Z][A-Z,.!]*\\s)(?<![A-Za-z0-9@./_-])${a.replace('&', '\\&')}(?![A-Za-z0-9@_])(?!\\s[A-Z]{2})`).test(all) || /^(XX+|OO+)$/.test(a)) continue;
    const e = a;
    if (new RegExp(`${e}\\s*[(（][^)）]*[가-힣a-z]|[가-힣A-Za-z]\\s*[(（][^)）]{0,20}${e}\\s*[,)）:]|${e}\\s*:\\s*[가-힣]`).test(all)) continue;
    out.abbr.push(`${a}(${c}회)`);
  }
}

// ── 보고서 ──────────────────────────────────────────────────
function report(file, isMd) {
  const L = [`# 제출 전 점검 결과 (자동 탐지 후보)`, '', `- 문서: ${path.basename(file)}`, `- 문단 ${doc.paras.length}개, 표 ${doc.tables.length}개, 한글 메모 ${isMd ? '확인 불가(변환본)' : doc.memos.length + '개'}, 변경 추적 표시 ${isMd ? '확인 불가' : doc.tracked + '개'}`, ''];
  const sec = (t, a, max = 60) => { L.push(`## ${t}: ${a.length}건`, ''); a.slice(0, max).forEach((x, i) => L.push(`${i + 1}. [${x.where}] ${x.what} — ${x.why}`)); if (a.length > max) L.push(`… 외 ${a.length - max}건`); L.push(''); };
  sec('1. 한글 메모', out.memo, 200); sec('2. 본문에 남은 작업 문구', out.left); sec('3. 빈칸·자리표시', out.blank, 100); sec('4. 숫자 불일치', out.num); L.push(`(표의 합계 ${doc.sums}곳을 검산함)`, '');
  L.push(`## 5. 같은 항목인데 숫자가 다른 후보: ${out.cross.length}건`, '', '항목·시점·범위가 다르면 정상이다. 문맥을 읽고 판단한다.', '');
  out.cross.slice(0, 40).forEach((e, i) => { L.push(`${i + 1}. ${e.label} (${e.unit})`); for (const [v, x] of e.v) L.push(`   - ${v}${e.unit}: [${x.where}] ${x.text}`); });
  L.push('', `## 6. 빨간 글씨: ${isMd ? '확인 불가' : out.red.length + '곳'}`, '', '수정 표시로 쓴 색인지 확인한다. 강조용일 수도 있다.', '');
  out.red.slice(0, 30).forEach((r, i) => L.push(`${i + 1}. [${loc(r.where)}] ${cut(r.text, 90)}`));
  L.push('');
  sec('7. 날짜와 요일 불일치', out.date); L.push(`(요일이 적힌 날짜 ${doc.dates}곳을 달력과 대조함. 연도가 없는 날짜는 문서에 나온 연도들과 비교함)`, '');
  sec('8. 제목 번호 중복·건너뜀', out.order, 30); L.push('한글의 자동 번호로 매긴 제목은 글자로 저장되지 않아 확인하지 못한다.', '');
  L.push(`## 9. 문구 후보(참고): ${out.word.length}건`, '', '오류가 아니다. 어색하거나 근거 없는 표현만 골라 제안한다.', '');
  for (const why of WORD.map(w => w[1])) { const a = out.word.filter(x => x.why === why); if (a.length) { L.push(`- ${why}: ${a.length}곳`); a.slice(0, 5).forEach(x => L.push(`   - [${x.where}] …${x.what}`)); } }
  L.push('', `## 10. 풀이가 없는 영문 약어(참고): ${out.abbr.length}개`, '', out.abbr.join(', ') || '없음');
  return L.join('\n') + '\n';
}

const args = process.argv.slice(2), opt = k => { const i = args.indexOf(k); return i >= 0 ? args.splice(i, 2)[1] : null; };
const outFile = opt('--out'), textFile = opt('--text'), file = args[0];
if (!file) { console.error('사용법: node check.mjs 문서.hwpx [--out 보고서.md] [--text 본문.txt]'); process.exit(2); }
try {
  const ext = path.extname(file).toLowerCase();
  if (![ '.hwpx', '.md' ].includes(ext)) throw new Error(`${ext || '확장자 없는'} 파일은 바로 읽지 못합니다. 한글에서 HWPX로 저장하거나 kordoc으로 .md로 변환하세요.`);
  for (const o of [outFile, textFile]) if (o && path.resolve(o) === path.resolve(file)) throw new Error('출력 파일이 원본과 같습니다.');
  ext === '.md' ? readMd(file) : readHwpx(file);
  checkLeftovers(); checkBlanks(); checkNumbers(); checkCross(); checkDates(); checkOrder(); checkWords();
  const rep = report(file, ext === '.md');
  if (textFile) fs.writeFileSync(textFile, doc.blocks.map(b => b.table ? `\n[표${b.table.no}]` : (b.where.table ? `  (${b.where.r + 1}행 ${b.where.c + 1}열) ` : '') + b.text).join('\n'), 'utf8');
  if (outFile) { fs.writeFileSync(outFile, rep, 'utf8'); console.log(`memo=${out.memo.length} left=${out.left.length} blank=${out.blank.length} number=${out.num.length} cross=${out.cross.length} red=${out.red.length} date=${out.date.length} order=${out.order.length} word=${out.word.length} abbr=${out.abbr.length}`); }
  else process.stdout.write(rep);
} catch (e) { console.error('오류: ' + e.message); process.exit(1); }

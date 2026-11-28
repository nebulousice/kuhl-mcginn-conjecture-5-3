"""KM-1 prover helper: recover the relation signs of Kuhl-McGinn Def. 5.1 from the PDF itself.

Why: `pdftotext` drops the glyphs of the font MSAM10 (the paper's <= and >= signs), so the
text layer reads "b + 2 n 2b + 1".  No PDF renderer is installed on this machine.  This script
reads the PDF's page content streams directly and maps every character code to its glyph NAME
through the encoding stored in the embedded Type 1 font program (the cleartext
"dup <code> /<glyphname> put" lines).  Nothing is guessed: a code with no name is printed as
<font:code>.

Usage (the PDF is not stored in the repo; pass a local copy; use -I because the PDF is
downloaded data):
    python -I km_pdf_glyphs.py <path-to-ajc_v68_p186.pdf> [--lines]
Expected sha256 of the PDF: bd3b9722a9089612aa0910418a24c683e398c811dc53004a9fecb8846275d257

Output: sha256, the glyph table of the relation-sign font, the list of fonts that contain a
Gamma or Phi glyph, and assertion checks on the formulas of Def. 5.1, of the observation after
it, of Conj. 5.3 and of the remark after it (journal pages 186, 187, 193, 196, 197 = PDF pages
1, 2, 8, 11, 12).  With --lines it also prints a glyph-level transcript of every line of those
pages that contains a relation sign or the capital Greek letter; that option prints text of the
paper and is meant for reading on your own machine, not for archiving.  Standard library only.
"""
import sys
import re
import zlib
import hashlib

EXPECT_SHA = "bd3b9722a9089612aa0910418a24c683e398c811dc53004a9fecb8846275d257"

UNI = {
    "lessorequalslant": "<=", "greaterorequalslant": ">=", "Gamma": "GAMMA", "Phi": "PHI",
    "element": " in ", "minus": "-", "plus": "+", "equal": "=", "backslash": "\\",
    "propersubset": " subset ", "reflexsubset": " subseteq ", "negationslash": "/",
    "parenleft": "(", "parenright": ")", "bracketleft": "[", "bracketright": "]",
    "comma": ",", "period": ".", "semicolon": ";", "colon": ":", "hyphen": "-", "endash": "--",
    "zero": "0", "one": "1", "two": "2", "three": "3", "four": "4", "five": "5", "six": "6",
    "seven": "7", "eight": "8", "nine": "9", "fi": "fi", "fl": "fl", "ffi": "ffi", "ff": "ff",
    "quoteright": "'", "slash": "/", "less": "<", "greater": ">", "multiply": "x",
    "braceleft": "{", "braceright": "}", "bar": "|", "periodcentered": ".", "prime": "'",
    "alpha": "alpha", "beta": "beta", "gamma": "gamma", "theta": "theta", "lambda": "lambda",
    "sigma": "sigma", "delta": "delta", "epsilon1": "eps", "union": " cup ",
    "intersection": " cap ", "emptyset": "0/", "arrowright": "->", "bullet": "*",
    "openbullet": "o", "dieresis": '"', "numbersign": "#", "at": "@",
}


def parse_objects(data):
    objs = {}
    for m in re.finditer(rb"(?m)^(\d+) (\d+) obj", data):
        start = m.end()
        end = data.find(b"endobj", start)
        objs[int(m.group(1))] = data[start:end]
    return objs


def stream_of(body):
    i = body.find(b"stream")
    if i < 0:
        return None
    head = body[:i]
    j = i + 6
    if body[j:j + 2] == b"\r\n":
        j += 2
    elif body[j:j + 1] == b"\n":
        j += 1
    raw = body[j:body.rfind(b"endstream")]
    if b"/FlateDecode" in head:
        raw = zlib.decompressobj().decompress(raw)
    return head, raw


def all_objects(data):
    objs = parse_objects(data)
    out = {}
    for num, body in objs.items():
        s = stream_of(body)
        if s and b"/ObjStm" in s[0]:
            head, raw = s
            n = int(re.search(rb"/N\s+(\d+)", head).group(1))
            first = int(re.search(rb"/First\s+(\d+)", head).group(1))
            nums = list(map(int, raw[:first].split()))
            for t in range(n):
                off = nums[2 * t + 1]
                nxt = nums[2 * t + 3] if t + 1 < n else len(raw) - first
                out[nums[2 * t]] = raw[first + off:first + nxt]
        else:
            out[num] = body
    return out


def ref(b, key):
    m = re.search(rb"/" + key + rb"\s+(\d+) 0 R", b)
    return int(m.group(1)) if m else None


def page_list(objs):
    root = next(n for n, b in objs.items() if re.search(rb"/Type\s*/Catalog", b))
    pages = []

    def walk(n):
        b = objs[n]
        if re.search(rb"/Type\s*/Pages", b):
            kids = re.search(rb"/Kids\s*\[([^\]]*)\]", b).group(1)
            for k in re.findall(rb"(\d+) 0 R", kids):
                walk(int(k))
        else:
            pages.append(n)

    walk(ref(objs[root], b"Pages"))
    return pages


def font_encoding(objs, fnum):
    """(BaseFont, {code: glyphname}) from the embedded Type 1 program's cleartext part."""
    fb = objs[fnum]
    base = re.search(rb"/BaseFont\s*/(\S+)", fb).group(1).decode()
    desc = objs[ref(fb, b"FontDescriptor")]
    head, raw = stream_of(objs[ref(desc, b"FontFile")])
    clear = raw[:int(re.search(rb"/Length1\s+(\d+)", head).group(1))]
    enc = {int(c): g.decode() for c, g in re.findall(rb"dup (\d+)\s*/(\S+) put", clear)}
    return base, enc


NUM = re.compile(rb"[-+]?\d*\.?\d+")
TOKEN = re.compile(rb"\((?:\\.|[^\\()])*\)|\[|\]|<[0-9A-Fa-f\s]*>|/[^\s/\[\]()<>]+|[-+]?\d*\.?\d+|[A-Za-z'\"*]+")


def unescape(s):
    out = bytearray()
    i = 0
    while i < len(s):
        c = s[i]
        if c == 0x5C:
            i += 1
            d = s[i]
            if chr(d) in "01234567":
                j = i
                while j < len(s) and j < i + 3 and chr(s[j]) in "01234567":
                    j += 1
                out.append(int(s[i:j], 8) & 255)
                i = j
                continue
            out.append({ord("n"): 10, ord("r"): 13, ord("t"): 9, ord("b"): 8, ord("f"): 12}.get(d, d))
        else:
            out.append(c)
        i += 1
    return bytes(out)


def transcript(objs, pnum):
    """List of lines; each line is a list of (basefont, code, glyphname-or-None) or ' '."""
    pb = objs[pnum]
    res = objs[ref(pb, b"Resources")]
    fonts = {}
    fm = re.search(rb"/Font\s*<<(.*?)>>", res, re.S).group(1)
    for name, num in re.findall(rb"/(F\d+)\s+(\d+) 0 R", fm):
        fonts[name.decode()] = font_encoding(objs, int(num))
    _, content = stream_of(objs[ref(pb, b"Contents")])
    # Text position: BT resets the line origin; Td/TD add to it; Tm sets it.  pdfTeX writes the
    # glyphs in reading order, so a new line starts when the baseline moves by more than TOL
    # points (sub/superscripts move it by less; the line spacing is about 14.5 points).
    TOL = 5.0
    lines, cur, stack, font = [], [], [], None
    in_array, arr = False, []
    pos = [0.0, 0.0]
    base_y = [None]

    def newline_if_needed():
        if base_y[0] is None or abs(pos[1] - base_y[0]) > TOL:
            if cur:
                lines.append(list(cur))
                del cur[:]
            base_y[0] = pos[1]

    def show(s):
        newline_if_needed()
        base, enc = fonts[font]
        for code in s:
            cur.append((base, code, enc.get(code)))

    for m in TOKEN.finditer(content):
        t = m.group(0)
        if t.startswith(b"(") and t.endswith(b")"):
            s = unescape(t[1:-1])
            (arr if in_array else stack).append(s)
        elif t == b"[":
            in_array, arr = True, []
        elif t == b"]":
            in_array = False
            stack.append(list(arr))
        elif NUM.fullmatch(t):
            (arr if in_array else stack).append(float(t))
        elif t.startswith(b"/"):
            stack.append(t[1:].decode())
        else:
            op = t.decode()
            if op == "BT":
                pos[0], pos[1] = 0.0, 0.0
            elif op == "Tf":
                font = stack[-2]
            elif op == "Tj":
                show(stack[-1])
            elif op == "TJ":
                for x in stack[-1]:
                    if isinstance(x, bytes):
                        show(x)
                    elif x < -200:
                        cur.append(" ")
            elif op in ("Td", "TD"):
                pos[0] += stack[-2]
                pos[1] += stack[-1]
                cur.append(" ")
            elif op == "Tm":
                pos[0], pos[1] = stack[-2], stack[-1]
                cur.append(" ")
            stack = []
    lines.append(cur)
    return [ln for ln in lines if any(g != " " for g in ln)]


def render(line):
    out = []
    for g in line:
        if g == " ":
            out.append(" ")
            continue
        base, code, name = g
        if name is None:
            out.append("<%s:%d>" % (base.split("+")[-1], code))
        elif len(name) == 1:
            out.append(name)
        else:
            out.append(UNI.get(name, "<" + name + ">"))
    return re.sub(r" +", " ", "".join(out)).strip()


def main():
    show_lines = "--lines" in sys.argv[2:]
    data = open(sys.argv[1], "rb").read()
    sha = hashlib.sha256(data).hexdigest()
    print("pdf sha256:", sha)
    print("matches the audited file:", sha == EXPECT_SHA)
    print("python:", sys.version.split()[0])
    objs = all_objects(data)
    pages = page_list(objs)
    print("pdf pages:", len(pages), "(journal pages 186..%d)" % (185 + len(pages)))
    fails = []

    def check(cond, msg):
        print(("  ok    " if cond else "  FAIL  ") + msg)
        if not cond:
            fails.append(msg)

    # fonts
    print("\nfonts and their capital-Greek / relation glyphs (from the embedded font programs):")
    seen = {}
    for n, b in sorted(objs.items()):
        if re.search(rb"/Type\s*/Font\s", b) and b"/BaseFont" in b:
            base, enc = font_encoding(objs, n)
            seen[base] = enc
            special = {c: g for c, g in enc.items()
                       if g in ("Gamma", "Phi", "lessorequalslant", "greaterorequalslant",
                                "lessequal", "greaterequal", "less", "greater")}
            if special:
                print("   %-18s %s" % (base, sorted(special.items())))
    allglyphs = set(g for enc in seen.values() for g in enc.values())
    check("Phi" not in allglyphs, "no font in the PDF contains a glyph named Phi")
    check("Gamma" in allglyphs, "a font in the PDF contains the glyph Gamma")
    check("lessequal" not in allglyphs and "greaterequal" not in allglyphs,
          "no font contains lessequal/greaterequal: every <=, >= is a MSAM10 slanted sign")
    msam = next(enc for base, enc in seen.items() if base.endswith("MSAM10"))
    check(msam == {54: "lessorequalslant", 62: "greaterorequalslant"},
          "MSAM10 encoding is exactly {54: lessorequalslant, 62: greaterorequalslant}")

    # transcripts
    want = {1: 186, 2: 187, 8: 193, 11: 196, 12: 197}
    text = {}
    for p, jp in want.items():
        lines = [render(ln) for ln in transcript(objs, pages[p - 1])]
        text[jp] = lines
        hits = [ln for ln in lines if "<=" in ln or ">=" in ln or "GAMMA" in ln or "PHI" in ln]
        print("journal page %d (pdf page %d): %d lines with a relation sign or GAMMA" % (jp, p, len(hits)))
        if show_lines:
            for ln in hits:
                print("   | " + ln)

    def has(jp, pattern):
        rx = re.compile(pattern)
        return any(rx.search(re.sub(r"\s+", "", ln)) for ln in text[jp])

    print("\nassertions (whitespace removed before matching):")
    check(has(196, r"b\+2<=n<=2b\+1"), "Def. 5.1, range of n: b + 2 <= n <= 2b + 1")
    check(has(196, r"n=b\+1\+jandj<=i<=b"), "Def. 5.1, j and range of i: n = b + 1 + j, j <= i <= b")
    check(has(197, r"b\+j-i<=k<=b"), "Def. 5.1 (i), range of k: b + j - i <= k <= b")
    check(has(197, r"i\+k\+2>=b\+j\+2"), "observation after Def. 5.1, count of symbols: i + k + 2 >= b + j + 2")
    check(has(197, r"ofX\(withb\+j-i<=k<=b\)containsT"),
          "Def. 5.1 (i): the array in clause (i) is printed as X; the rows in question contain the set T")
    check(has(197, r"lastcolumnofXcontains2symbolsfrom\[n\]\\T"),
          "Def. 5.1 (ii): last column of X, 2 symbols, from [n] minus T")
    check(has(197, r"GAMMAbbethesetofisotopisms"),
          "the set of isotopes of bad arrays is named GAMMA with subscript b")
    check(has(197, r"n>=2b\+2"), "remark after Conj. 5.3, range: n >= 2b + 2")
    check(has(197, r"Conjecture5\.3\.LetA in PLS\(2,b;n\)\.ThenAcannotbecompletedifandonlyif".replace(" ", "")),
          "Conj. 5.3: hypothesis is membership of A in PLS(2,b;n), no condition on b, n; the assertion is an equivalence with non-completability")
    check(has(197, r"^A in GAMMAb\.$".replace(" ", "")), "Conj. 5.3 ends with membership of A in GAMMA_b")
    check(has(196, r"forb>=3") and has(196, r"forb>=2"),
          "Section 5: the title has b >= 3 and the first paragraph has b >= 2")
    check(has(193, r"GAMMAdenotethesetofallisotopisms"),
          "Section 4 names the set of isotopes of Y and Z GAMMA (no subscript)")
    check(has(187, r"forn>=6"), "p. 187: PLS(2,2;n) with n >= 6")
    check(has(186, r"firstarowsandfirstbcolumnsarefilled"),
          "p. 186: PLS(a,b;n) = first a rows and first b columns filled")
    check(has(187, r"rows,columns,$") or has(187, r"therows,columns"),
          "p. 187: an isotopism permutes rows, columns (and symbols)")
    print("\nfailed checks: %d" % len(fails))
    print("PASS" if not fails else "FAIL")
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Gate for results/schur-single-test (Tanbir Ahmed, Luis Boza, M. Pastora Revuelta, arXiv:2612.27463v1, final question).

Question: for k >= 6 with k mod 11 not in {6,7,8,9}, when does the single green test x + y + (k-2)z = t give the correct
threshold S(3;2,2,k), and does it then give exactly the extremal colorings? S(3;2,2,k) = 9k - 4, or 9k - 5 if k = 1 (mod 5),
is the paper's Theorem 1.1 (cited, not re-derived here).

What this gate re-derives, standard library only:
  1. The explicit colorings in the Lean package (k = 13-16 defeat the test on [S]; k = 12 passes it on [103] without being
     valid), read from the Lean sources and re-checked two ways.
  2. The uniform construction for k >= 21, for every k = 21..1000 and a few larger k, on [10k - 11] and on [S].
  3. The CNF encodings: regenerated, SHA-256 equal to the hashes printed on the runner that produced the certificates, and
     equal as clause sets to a second, separately written enumeration of the forbidden configurations.
  4. The five LRAT certificates (suff 10, 11, 12 and ext 10, 11) with the folder's own checker, src/lrat_check.py.
  5. Valid colorings of [85] and [93] (k = 10, 11), which with the certificates pin S(3;2,2,10) = 86 and S(3;2,2,11) = 94.
  6. Planted controls: corrupted certificates, a certificate against a satisfiable formula, corrupted colorings, the
     construction outside its window, and a missing clause must all be rejected.
Exit 0 only if every check passes.
"""
import gzip
import hashlib
import json
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parent
sys.path.insert(0, str(HERE))
from encode import S_of, V, base, ksum_clauses, suff, ext, cnf_text  # noqa: E402
from lrat_check import lrat_check  # noqa: E402

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


def sha(text):
    return hashlib.sha256(text.encode() if isinstance(text, str) else text).hexdigest()


# The five certificates: CNF and decompressed-LRAT SHA-256, sizes and lemma counts as printed on GitHub Actions
# (search runs 50535177334, 50535180622, 50535183721, 50535186620, 50535189862; the same hashes again in run 50535668795).
CERTS = {
    "suff10": dict(k=10, N=86, vars=258, clauses=9772, lemmas=1740,
                   cnf="da11b6635599e5c87d496ed120a1c68965333798c8bbdfe9f6a4ded9a34cf205",
                   lrat="b4e3568783156ce88a56bc584186bc39b4398ceef2623285272808f51679e495"),
    "suff11": dict(k=11, N=94, vars=282, clauses=11414, lemmas=1587,
                   cnf="49e5a69ef27802ea8585c18184260fbabae7383be48dce5c393db697799c9d8f",
                   lrat="13833d1c9385ef1bce24db63a880f79af5753fada34ca0bf54b6399d7e062bd8"),
    "suff12": dict(k=12, N=104, vars=312, clauses=13889, lemmas=1918,
                   cnf="285c9e78ec422252885902e7e49c18bf81b84ea7bb3f09b47e36d562e9276b40",
                   lrat="ea009a9b5dd00bd79ce4011372c1c1c0ed2aab48993a11d3780db782f6e7a613"),
    "ext10": dict(k=10, N=85, vars=30241, clauses=68725, lemmas=1392,
                  cnf="4e431b684416946f1956e0b217de30ce33828d5bc5db88c52bc71efa598ffe23",
                  lrat="57a15c8b17e9600a07591424a13d8d22092e16f86e3869fab4112fb7fb865baa"),
    "ext11": dict(k=11, N=93, vars=39997, clauses=89658, lemmas=2829,
                  cnf="aa3f5b54162ad6d70ad83869c173b35cb625328b0bd54c640ed91c3f1f6c2f84",
                  lrat="951988ae1641f5beaf505d62c7b98f0c41a6124aee4964a30c996e076e5ded34"),
}
# Satisfiable control formulas from the same runs (the solver found models), to show the encoder here is the one that ran.
CONTROLS = {
    "suff(10, 85)": (lambda: suff(10, 85), "46315a943bb54097c573feeb967a4bb0866898d8bd191cdc7640816158dda131"),
    "suff(11, 93)": (lambda: suff(11, 93), "9e8e11d45b2967f6804810a447f0c5fdcc221c2d5023d4b5c36976543548e0fe"),
    "suff(12, 103)": (lambda: suff(12, 103), "0a056084fb7da1a997cb741a83428624770a1b4273552809afa29409b3d76501"),
    "suff(13, 113)": (lambda: suff(13, 113), "ec229d75749396aaef9816c49ef2cd6ce9ed84573df72ab86c30428630232bf2"),
    "ext(12)": (lambda: ext(12), "2ecab358a1ede2c0493e1d399de8cca4422da7a208d006a268eee56ba6d9696c"),
}


# ---------------------------------------------------------------- colorings: two independent checkers

def classes(col):
    """col: dict n -> 'R'/'B'/'G' on [N]."""
    return ({n for n, c in col.items() if c == "R"}, {n for n, c in col.items() if c == "B"},
            {n for n, c in col.items() if c == "G"})


def sum_free_brute(S):
    return not any(x + y in S for x in S for y in S)


def test_solution_brute(G, k):
    """A green solution (x, y, z, t) of x + y + (k-2)z = t, by brute force over all ordered triples, or None."""
    Gs = sorted(G)
    for x in Gs:
        for y in Gs:
            for z in Gs:
                if x + y + (k - 2) * z in G:
                    return (x, y, z, x + y + (k - 2) * z)
    return None


def mask(S):
    m = 0
    for n in S:
        m |= 1 << n
    return m


def sum_free_bits(S):
    M = mask(S)
    return all(not ((M << x) & M) for x in S)


def test_free_bits(G, k):
    M = mask(G)
    P = 0
    for x in G:
        P |= M << x  # P = G + G
    return all(not ((P << ((k - 2) * z)) & M) for z in G)


def k_sums(G, k, N):
    """The set of sums of k elements of G (repetition allowed) that are at most N."""
    sums = {0}
    for _ in range(k):
        sums = {a + g for a in sums for g in G if a + g <= N}
    return sums


def satisfies(cl, true_vars):
    return all(any((l > 0) == (abs(l) in true_vars) for l in c) for c in cl)


def coloring_vars(col):
    return {V("RBG".index(c), n) for n, c in col.items()}


# ---------------------------------------------------------------- 1. Sval and N_k

print("== The cited value S(3;2,2,k) and N_k")
check("S_of(k) for k = 10..16 is 86, 94, 104, 113, 122, 131, 139 (Theorem 1.1)",
      [S_of(k) for k in range(10, 17)] == [86, 94, 104, 113, 122, 131, 139])
check("N_k = 9(k-1) + 4 - eps (eps = 1 iff 5 | k-1) equals S - 1 for k = 2..2000",
      all(9 * (k - 1) + 4 - (1 if (k - 1) % 5 == 0 else 0) == S_of(k) - 1 for k in range(2, 2001)))
check("S_of(k) <= 9k - 4 <= 10k - 11 for every k >= 7 (checked to 10^5)",
      all(S_of(k) <= 9 * k - 4 <= 10 * k - 11 for k in range(7, 100001)))

# ---------------------------------------------------------------- 2. Lean witnesses

print("== Explicit colorings, read from the Lean package")
LEAN = FOLDER / "lean" / "SchurSingleTest"


def lean_coloring(module):
    src = (LEAN / f"{module}.lean").read_text()
    masks = {c: int(v) for c, v in re.findall(r"def (red|blue|green)Mask : ℕ := (\d+)", src)}
    N = int(re.search(r"sumFreeCheck (\d+) redMask", src).group(1))
    kk = int(re.search(r"greenCheck \d+ \((\d+) - 2\) greenMask", src).group(1))
    col = {}
    clash = False
    for c, name in (("R", "red"), ("B", "blue"), ("G", "green")):
        for n in range(masks[name].bit_length()):
            if masks[name] >> n & 1:
                clash |= n in col
                col[n] = c
    return kk, N, col, clash


WIT = {}
for k in (13, 14, 15, 16):
    kk, N, col, clash = lean_coloring(f"K{k}")
    WIT[k] = (N, col)
    R, B, G = classes(col)
    check(f"k = {k}: K{k}.lean tests k = {kk} on [{N}] and N = S(3;2,2,{k})", kk == k and N == S_of(k))
    check(f"k = {k}: the three masks partition exactly {{1, ..., {N}}}", not clash and set(col) == set(range(1, N + 1)))
    check(f"k = {k}: red and blue sum-free (brute force and bit sets)",
          sum_free_brute(R) and sum_free_brute(B) and sum_free_bits(R) and sum_free_bits(B))
    check(f"k = {k}: no green solution of x + y + {k - 2}z = t (brute force and bit sets)",
          test_solution_brute(G, k) is None and test_free_bits(G, k))
    check(f"k = {k}: the coloring satisfies every clause of suff({k}, {N})", satisfies(suff(k, N), coloring_vars(col)))

kk, N, col12, clash = lean_coloring("Extremal12")
R, B, G = classes(col12)
check("k = 12: Extremal12.lean tests k = 12 on [103] = [N_12]", kk == 12 and N == 103 == S_of(12) - 1)
check("k = 12: the masks partition exactly {1, ..., 103}", not clash and set(col12) == set(range(1, 104)))
check("k = 12: red and blue sum-free, no green solution of x + y + 10z = t (two ways each)",
      sum_free_brute(R) and sum_free_brute(B) and sum_free_bits(R) and sum_free_bits(B)
      and test_solution_brute(G, 12) is None and test_free_bits(G, 12))
src12 = (LEAN / "Extremal12.lean").read_text()
summ = [int(x) for x in re.search(r"def summands : Fin 12 → ℕ := !\[([\d, ]+)\]", src12).group(1).split(",")]
check("k = 12: not valid: the Lean summands (nine 5s, three 6s) are green and their total 63 is green",
      len(summ) == 12 and summ.count(5) == 9 and summ.count(6) == 3 and all(s in G for s in summ) and sum(summ) == 63 in G)
check("k = 12: the k-sum set of green meets green (independent of the summands)", bool(k_sums(G, 12, 103) & G))
check("k = 12: the coloring satisfies every clause of suff(12, 103)", satisfies(suff(12, 103), coloring_vars(col12)))

# ---------------------------------------------------------------- 3. Uniform construction

print("== Uniform construction for k >= 21")


def uniform(k, N):
    L = (k - 3) // 3
    m = 6 * L + 5 if L % 5 == 1 else 6 * L + 4
    w = pow(5, -1, m)
    col = {}
    for n in range(1, N + 1):
        r = w * n % m
        if r <= L or r >= m - L:
            col[n] = "G"
        elif L + 1 <= r <= 2 * L + 1 or m - 2 * L - 1 <= r <= m - L - 1:
            col[n] = "B"
        else:
            col[n] = "R"
    return L, m, col


def uniform_ok_bits(k, N):
    _, _, col = uniform(k, N)
    R, B, G = classes(col)
    return sum_free_bits(R) and sum_free_bits(B) and test_free_bits(G, k)


KS = list(range(21, 1001)) + [2000, 2001, 5000, 5001]
bad = [k for k in KS if not uniform_ok_bits(k, 10 * k - 11)]
check(f"bit sets: the coloring of [10k - 11] has red, blue sum-free and no green test solution for k = 21..1000, "
      f"2000, 2001, 5000, 5001 ({len(KS)} values; failures: {bad[:5]})", not bad)
bad = [k for k in range(21, 1001) if not uniform_ok_bits(k, S_of(k))]
check(f"bit sets: the same on [S(3;2,2,k)] for k = 21..1000 (failures: {bad[:5]})", not bad)
bad = []
for k in range(21, 26):
    _, _, col = uniform(k, 10 * k - 11)
    R, B, G = classes(col)
    if not (sum_free_brute(R) and sum_free_brute(B) and test_solution_brute(G, k) is None):
        bad.append(k)
check(f"brute force over all ordered pairs and triples: the same for k = 21..25 (failures: {bad})", not bad)
check("the only green integer in [1, 9] is 5, and its residue w * 5 mod m is 1, for k = 21..1000",
      all({n for n, c in uniform(k, 9)[2].items() if c == "G"} == {5} and pow(5, -1, uniform(k, 1)[1]) * 5 % uniform(k, 1)[1] == 1
          for k in range(21, 1001)))


def params_ok(k):
    L, m, _ = uniform(k, 0)
    return L >= 6 and m in (6 * L + 4, 6 * L + 5) and m % 5 != 0 and 3 * L + 3 <= k <= 3 * L + 5


check("L >= 6, m is 6L + 4 or 6L + 5, 5 does not divide m, and 3L + 3 <= k <= 3L + 5, for k = 21..10^4",
      all(params_ok(k) for k in range(21, 10001)))

# ---------------------------------------------------------------- 4. Valid colorings for k = 10, 11

print("== Valid colorings of [S - 1] for k = 10, 11")
VALID = json.loads((HERE / "data" / "valid_colorings.json").read_text())
for k in (10, 11):
    s = VALID[str(k)]
    col = {i + 1: c for i, c in enumerate(s)}
    R, B, G = classes(col)
    check(f"k = {k}: a coloring of [{len(s)}] = [S - 1] with red and blue sum-free", len(s) == S_of(k) - 1
          and set(s) <= set("RBG") and sum_free_brute(R) and sum_free_brute(B))
    check(f"k = {k}: its green class is {k}-sum-free (so it is valid, and it passes the test)",
          not (k_sums(G, k, len(s)) & G) and test_solution_brute(G, k) is None)

# ---------------------------------------------------------------- 5. CNF encodings

print("== CNF encodings")
CNF = {}
for name, d in CERTS.items():
    cl = suff(d["k"]) if name.startswith("suff") else ext(d["k"])
    text = cnf_text(cl)
    CNF[name] = text
    nv = max(abs(l) for c in cl for l in c)
    check(f"{name}: regenerated CNF on [{d['N']}] has {nv} variables, {len(cl)} clauses, SHA-256 {sha(text)[:12]}... "
          f"as on the runner", nv == d["vars"] and len(cl) == d["clauses"] and sha(text) == d["cnf"]
          and (S_of(d["k"]) if name.startswith("suff") else S_of(d["k"]) - 1) == d["N"])
for name, (make, h) in CONTROLS.items():
    check(f"control formula {name}: SHA-256 as on the runner", sha(cnf_text(make())) == h)


def forbidden(k, N, with_test=True):
    """Second enumeration, written separately: every forbidden monochromatic configuration as a set of literals."""
    out = set()
    for i in range(1, N + 1):
        out.add(frozenset(V(c, i) for c in range(3)))
        for a in range(3):
            for b in range(a + 1, 3):
                out.add(frozenset((-V(a, i), -V(b, i))))
    for c in (0, 1):
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                if x + y <= N:
                    out.add(frozenset((-V(c, x), -V(c, y), -V(c, x + y))))
    if with_test:
        for x in range(1, N + 1):
            for y in range(1, N + 1):
                for z in range(1, N + 1):
                    t = x + y + (k - 2) * z
                    if t <= N:
                        out.add(frozenset((-V(2, x), -V(2, y), -V(2, z), -V(2, t))))
    return out


for k in (10, 11, 12):
    N = S_of(k)
    check(f"suff{k}: the clause set equals a separate enumeration of all forbidden configurations on [{N}]",
          {frozenset(c) for c in suff(k)} == forbidden(k, N))
for k in (10, 11):
    N = S_of(k) - 1
    base_part = {frozenset(c) for c in ext(k)[: len(base(k, N))]}
    check(f"ext{k}: its first part is exactly the forbidden configurations on [{N}]", base_part == forbidden(k, N))

# The k-sum gadget, both ways, on real colorings.
labels = {}
cl12 = ksum_clauses(12, 103, base(12, 103), labels)


def gadget_assignment(col, k, N, labels):
    """True values of every auxiliary variable for a coloring: reach(j, s) iff s is a sum of j green integers."""
    G = classes(col)[2]
    sums = {1: set(G) & set(range(1, N + 1))}
    for j in range(2, k + 1):
        sums[j] = {a + g for a in sums[j - 1] for g in G if a + g <= N}
    true = coloring_vars(col)
    for v, lab in labels.items():
        if lab[0] == "reach" and lab[2] in sums[lab[1]]:
            true.add(v)
        elif lab[0] == "p" and lab[3] in G and lab[2] - lab[3] in sums[lab[1] - 1]:
            true.add(v)
        elif lab[0] == "q" and lab[1] in G and lab[1] in sums[k]:
            true.add(v)
    return true


check("ext(12) gadget, completeness: the Lean k = 12 coloring with true auxiliary values satisfies every clause of ext(12)",
      satisfies(cl12, gadget_assignment(col12, 12, 103, labels)))
labels10 = {}
cl10 = ksum_clauses(10, 85, base(10, 85), labels10)
v10 = {i + 1: c for i, c in enumerate(VALID["10"])}
a10 = gadget_assignment(v10, 10, 85, labels10)
check("ext(10) gadget: the valid coloring of [85] satisfies every clause but the last (no green 10-sum is green)",
      satisfies(cl10[:-1], a10) and not satisfies(cl10[-1:], a10))

# ---------------------------------------------------------------- 6. LRAT certificates

print("== LRAT certificates (src/lrat/*.lrat.gz, checked with src/lrat_check.py)")
LRAT = {}
for name, d in CERTS.items():
    raw = gzip.decompress((HERE / "lrat" / f"{name}.lrat.gz").read_bytes())
    LRAT[name] = raw.decode().splitlines()
    t = time.time()
    ok, n, msg = lrat_check(CNF[name].splitlines(), LRAT[name])
    check(f"{name}: LRAT SHA-256 {sha(raw)[:12]}... as on the runner; accepted, {n} lemmas, {msg} ({time.time() - t:.1f} s)",
          sha(raw) == d["lrat"] and ok and n == d["lemmas"])

# ---------------------------------------------------------------- 7. Planted controls

print("== Planted controls (each must be rejected)")


def drop_one_hint(lines):
    out = list(lines)
    for i, line in enumerate(out):
        tok = line.split()
        if len(tok) > 2 and tok[1] != "d":
            j = tok.index("0", 1)
            hints = tok[j + 1:-1]
            if len(hints) >= 2:
                out[i] = " ".join(tok[: j + 1] + hints[1:] + ["0"])
                return out
    raise ValueError("no lemma with two hints")


for name, d in CERTS.items():
    ok, _, msg = lrat_check(CNF[name].splitlines(), drop_one_hint(LRAT[name]))
    check(f"{name}: LRAT with the first hint of one lemma removed is rejected ({msg})", not ok)
    weak = cnf_text(suff(d["k"], with_test=False) if name.startswith("suff") else ext(d["k"], with_test=False))
    ok, _, msg = lrat_check(weak.splitlines(), LRAT[name])
    check(f"{name}: the same LRAT against the formula without the green-test clauses (satisfiable) is rejected ({msg})", not ok)
    last = max(i for i, line in enumerate(LRAT[name]) if line.split()[1:2] == ["0"])  # the empty clause: "id 0 hints 0"
    ok, _, msg = lrat_check(CNF[name].splitlines(), LRAT[name][:last])
    check(f"{name}: the LRAT cut just before its empty clause is rejected ({msg})", not ok)
# A model of a weakened formula exists, so no certificate can be valid for it: show one for suff10.
check("suff10 without the test clauses is satisfiable: the valid coloring of [85] with 86 colored green violates no clause",
      satisfies(suff(10, with_test=False), coloring_vars({**v10, 86: "G"})))
N13, col13 = WIT[13]
bad13 = dict(col13)
bad13[2] = "G"  # the Lean planted defect: red element 2 recolored green
check("k = 13 coloring with red 2 recolored green: a green test solution is found (two ways)",
      test_solution_brute(classes(bad13)[2], 13) is not None and not test_free_bits(classes(bad13)[2], 13))
def uniform_with(L, k, N):
    m = 6 * L + 5 if L % 5 == 1 else 6 * L + 4
    w = pow(5, -1, m)
    G = {n for n in range(1, N + 1) if w * n % m <= L or w * n % m >= m - L}
    return G


check("construction outside its window (same L and m, k = 3L + 2): a green test solution appears for L = 6, 7, 10, 11, 30",
      all(not test_free_bits(uniform_with(L, 3 * L + 2, 10 * (3 * L + 2) - 11), 3 * L + 2) for L in (6, 7, 10, 11, 30)))
check("construction on [10k - 10]: (5, 5, 10, 10k - 10) is a green solution for k = 21, 22, 40, 41, 100",
      all({5, 10, 10 * k - 10} <= classes(uniform(k, 10 * k - 10)[2])[2] and 5 + 5 + (k - 2) * 10 == 10 * k - 10
          for k in (21, 22, 40, 41, 100)))
some = suff(10)
check("the clause-set comparison notices one missing clause", {frozenset(c) for c in some[1:]} != forbidden(10, 86))

print(f"\n{sum(OK)} of {len(OK)} checks passed in {time.time() - T0:.0f} s")
sys.exit(0 if all(OK) else 1)

```python
from itertools import combinations
from fractions import Fraction
from functools import lru_cache
from math import prod
from time import monotonic

words = """
++++++-++---++-+--+---+++---+++---++--+----++---+++++-+---++++++++++--
+++++++++---+--+------++----+----+++++----+-----+----++++--++-++--++++
+++++++--+-----++--+-----+---+--+--+++++-----++++++++++-++++++-+++++--
+++++++++--+-++++++----++---++--++-+++++++--+++----+--++++--++--+-++-+
++++++++++-----++++---+-----++---++++++-+-+---++++---++-+++++--++--++-
++++++++++-+--++-+----++--+-++---++++-++-+--++-+--+++--+-++-++--++-++-
+++++++-------++-+----+---++--+--+++--+---+++--+-------+-++--+--++-+--
++++++++++-+--+++++--+-++-+++++-+--+++++-+--+-+++++-+--++-+--+--+-----
+++++++++-+-+--++++---+-------+++--+++++-----+-+--+++--+-+-++++--++--+
++++++++++++--+++++++++++-+++++++--+++++++++--++++-++-----++-++--++--+
+++++++-------++++++++++-+++++---+-+++++++++-++++++--+++++++---+-----+
++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----
++++++++++++-+++++++++--++++--++--++++++++--+-+-+--+--+-+-++-+--++--+-
++++++++++++++-++++---+++-----+++-++++++-+--++-+--+--+-+++---++-+++-++
+++++++++-+-+++++++-+-++---+---++-+++++-+--+-+-+--+--++++---+--+-++--
++++++++++++++++++++++++++++++++---++-++-+-++--+-++-+++--+-++-++++++++
++++++++++++--+++++---------++----++-++---+++---++---+----+++-------+-
+++++++--+----++-+--+-+---+++-++-+++--+--++++--+-+--+--+-++-++-+++-++-
+++++++++++++++++++++++++-+-++-++--++++-+-++--+-++-++--------++--++---
+++++++++++++++++++++++++++-------++--+--+-++--++++++++--+++++++++++--
++++++-++-+++++++--------+--+-+++++++-++-+--++-++-++-+++++++-++--++-++
+++++++++++++++++++++++++++-------++++++++--+++-------++++--+---++++-+
++++++-+--+-++-+-+--+-+---+--++-++-++++++----+++--+-++-+++-++-++--++--
+++++++++---++-++-------+------++--++--+----++-----++--+-+-+-++--++--+
""".split()
assert len(set(words)) == 24 and all(len(w)==70 for w in words), [(i+1,len(w)) for i,w in enumerate(words) if len(w)!=70]
start = monotonic()
finite, ground = tuple(range(10)), tuple(range(11))
cls = (0,1,2,3,4,5,6,7,0,1)
def parity(s):
    return (-1)**sum(x>y for i,x in enumerate(s) for y in s[i+1:])
def ordered(tab,s):
    return 0 if len(set(s))<len(s) else parity(s)*tab[tuple(sorted(s))]
def dual(tab,E,r):
    out = {}
    for a in combinations(E,len(E)-r):
        c = tuple(i for i in E if i not in a)
        out[a] = parity(a+c)*tab[c]
    return out

def chambers(word):
    seed = dict(zip(combinations(range(8),4),(1 if c=="+" else -1 for c in word)))
    N = {a:ordered(seed,tuple(cls[i] for i in a)) for a in combinations(finite,4)}
    D = dual(N,finite,4)
    ext = D.copy()
    for a in combinations(finite,5):
        ext[a+(10,)] = next((v for i in finite if (v:=ordered(D,a+(i,)))),0)
    M = dual(ext,ground,6)
    coc = set()
    for a in combinations(ground,4):
        v = [ordered(M,a+(i,)) for i in ground]
        supp = sum(1<<i for i in ground if v[i])
        if supp:
            neg = sum(1<<i for i in ground if v[i]<0)
            coc.update(((supp,neg),(supp,supp^neg)))
    F,U = [],[]
    for p in range(1024):
        cover,at_inf = 0,False
        for supp,neg in coc:
            if (p & supp)==neg:
                cover |= supp
                at_inf |= not (supp & 1024)
        if cover==2047:
            F.append(p)
            if at_inf: U.append(p)
    assert (len(F),len(U))==(313,228)
    return [[tuple(p>>2 for p in X if (p&3)==s) for X in (F,U)] for s in range(4)]

bits = [1<<i for i in range(8)]
subs = [[j for j in range(256) if j&m==j] for m in range(256)]
def peel(P):
    H = set(P)
    ex = [0]*8
    while H:
        before = len(H)
        for p in sorted(H):
            I = sum(h for h in bits if p^h in H)
            if len(subs[I])>len(H) or not all(p^j in H for j in subs[I]):
                continue
            if any(q!=p and ((p^q)&I)==0 for q in H):
                continue
            # Replace row p by sum_{J subset I} (-b)_J row(p xor J).
            # Its p entry is prod_{i in I}(1-b_i^2); all others vanish.
            H.remove(p)
            for i,h in enumerate(bits):
                ex[i] += bool(I&h)
        if before==len(H): break
    core = min((tuple(sorted(q^p for q in H)) for p in H),default=())
    return core,tuple(ex)

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None
def bareiss(a):
    if not a: return 1
    if fmpz_mat is not None: return int(fmpz_mat(a).det())
    old = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot>0
        for i in range(k+1,len(a)):
            row = a[i]
            x = row[k]
            for j in range(k+1,i+1):
                row[j] = (pivot*row[j]-x*a[j][k])//old
        old = pivot
    return a[-1][-1]

dens = (3,5,7,11,13,17,19,23)
scale = prod(dens)
def weights(t):
    return tuple(Fraction(t if i<6 else 1,d) for i,d in enumerate(dens))
def scaled_table(t):
    nums = (t,)*6+(1,1)
    return tuple(prod(nums[i] if m & h else dens[i] for i,h in enumerate(bits)) for m in range(256))
tables = {t:scaled_table(t) for t in (1,2)}
@lru_cache(None)
def core_det(t,H):
    tab = tables[t]
    return Fraction(bareiss([[tab[p^q] for q in H] for p in H]),scale**len(H))

expected = {t:(1-prod(weights(t)[:6])**2)**4 for t in (1,2)}
print("Targets:",{t:str(v) for t,v in expected.items()},flush=True)
for k,word in enumerate(words,1):
    blocks = chambers(word)
    reduced = [[peel(P) for P in pair] for pair in blocks]
    diffs = []
    for t in (1,2):
        f = tuple(1-b*b for b in weights(t))
        dets = [[core_det(t,H)*prod(x**e for x,e in zip(f,ex)) for H,ex in pair] for pair in reduced]
        value = prod(u/a for a,u in dets)*prod(x**e for x,e in zip(f,(44,)*6+(30,30)))
        diffs.append(value-expected[t])
        if diffs[-1]:
            print("DISCREPANCY: seed, t, (det F, det U) pairs, normalized =",word,t,dets,value,flush=True)
    print("seed",k,"block sizes F/U",[(len(a),len(u)) for a,u in blocks],
          "remaining F/U",[(len(a[0]),len(u[0])) for a,u in reduced],
          "differences",*(str(x) for x in diffs),flush=True)
    if any(diffs) or monotonic()-start>265: break
print("Finished",k,"seeds in",round(monotonic()-start,1),"seconds")
```

```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations as C
from pathlib import Path

docs = sorted(str(p) for p in Path.cwd().rglob("*") if p.is_file() and
              (p.suffix.lower() in {".pdf", ".tex", ".bib", ".djvu", ".ps"} or
               any(s in p.name.lower() for s in ("welker", "varchenko", "hochstattler"))))
print("Offline source candidates under cwd:", docs[:25], "total:", len(docs), flush=True)

def parity(a):
    return (-1)**sum(x > y for j,x in enumerate(a) for y in a[j+1:])

def alt(ch,a):
    return parity(a)*ch[tuple(sorted(a))] if len(a)==len(set(a)) else 0

def dual(ch,n,r):
    out = {}
    for a in C(range(n), n-r):
        b = tuple(i for i in range(n) if i not in a)
        out[a] = parity(b+a)*ch[b]
    return out

ring = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
R = dict(zip(C(range(9),3), (1 if x=="+" else -1 for x in ring), strict=True))
N = {}
for a in C(range(11),4):
    s = tuple(i for i in a if i<8)
    N[a] = R[s] if len(s)==3 else R[s+(8,)] if len(s)==2 else 0
D = dual(N,11,4)
De = dict(D)
for a in C(range(11),6):
    De[a+(11,)] = next((v for i in range(11) if (v:=alt(D,a+(i,)))),0)
M = dual(De,12,7)

# Contract finite label 9 so that the old finite flat {9,10}, previously
# of zero restriction beta, now gives a genuinely nonzero finite-flat factor.
labels = [0,1,2,3,4,5,6,7,9,10,11]
n,r = len(labels),4
ch = {a:alt(M,(8,)+tuple(labels[i] for i in a)) for a in C(range(n),r)}
def mask(a):
    return sum(1<<i for i in a)
def ix(a):
    return [i for i in range(n) if a>>i&1]
def subs(a):
    b=a
    while True:
        yield b
        if not b:
            break
        b=(b-1)&a

E=(1<<n)-1
g=1<<(n-1)
j=1<<labels.index(9)
bases=[mask(a) for a,v in ch.items() if v]
rk=[max((a&b).bit_count() for b in bases) for a in range(E+1)]
flats=[a for a in range(E+1) if all(rk[a|1<<i]>rk[a] for i in ix(E^a))]
assert j in flats and j|g not in flats
closure=reduce(int.__or__,(1<<i for i in range(n) if rk[j|g|1<<i]==rk[j|g]),0)
print("Closure of {10} in (M/9)/g, external finite labels:",
      [labels[i]+1 for i in ix(closure & ~g)])

def inv(a,b):
    der=val=0
    for u in subs(b^a):
        d=rk[b]-rk[a|u]
        sg=(-1)**u.bit_count()
        der+=sg*d
        val+=sg*(-1)**d
    return (der*(-1)**(rk[b]-rk[a]-1) if rk[b]>rk[a] else 0,
            val*(-1)**(rk[b]-rk[a]))

coc,cir=set(),set()
for a in C(range(n),r-1):
    v=[alt(ch,a+(i,)) for i in range(n)]
    s,p=mask(i for i,x in enumerate(v) if x),mask(i for i,x in enumerate(v) if x>0)
    if s:
        coc.update(((s,p),(s,s^p)))
for a in C(range(n),r+1):
    v=[(-1)**i*ch[a[:i]+a[i+1:]] for i in range(r+1)]
    s,p=mask(i for i,x in zip(a,v) if x),mask(i for i,x in zip(a,v) if x>0)
    if s:
        cir.add((s,min(p,s^p)))
top=[p for p in range(E+1) if all((p&s) not in (c,s^c) for s,c in cir)]
feas=[p for p in top if p&g]
inf=[(s,c) for s,c in coc if not s&g]
U=[p for p in feas if any(p&s==c for s,c in inf)]
B=set(feas)-set(U)
assert all((E^s).bit_count()==r-1 for s,p in coc if p&g)

# At b_10=x=1, rows coincide precisely in pairs with the same projection.
# Take all other b_i in (0,1). The Gram on distinct projected words and its
# principal Gram on paired words are both positive definite tensor submatrices.
# Subtract one row and column per pair: cross terms are O(1-x); the
# difference/difference block is exactly 2(1-x) times the paired-word Gram.
# Thus the number of duplicate pairs is the EXACT determinant valuation.
def pairs(rows):
    a=set(rows)
    return [(x,x|j) for x in sorted(a) if not x&j and x|j in a]

vals=tuple(len(pairs(rows)) for rows in (top,feas,U))
print("Contracted sizes (central,feasible,unbounded,bounded):",
      len(top),len(feas),len(U),len(B))
print("Exact orders at b_10=1 (central V, feasible V, V_U):",vals)
print("Feasible duplicate pairs by number of bounded endpoints:",
      dict(sorted(Counter(int(x in B)+int(y in B) for x,y in pairs(feas)).items())))
terms=[]
for f in flats:
    if f!=E and f&g and f&j:
        b,t=inv(j,f)[0],inv(f,E)[1]
        if b*t:
            terms.append(([labels[i]+1 for i in ix(f&~g)],b,t))
print("Nonzero earlier-flat terms (K,beta,t):",terms)
w=inv(0,j)[0]*inv(j,E)[0]
assert vals[0]==2*vals[1]==inv(j,E)[1]
assert vals[2]==sum(b*t for _,b,t in terms)
assert vals[2]-vals[1]==-w
print("Witness with nonzero weight: order of Jacobi quotient =",vals[2]-vals[1],
      "; -beta(restriction) beta(contraction) =", -w)
```

```python
from math import comb
from collections import defaultdict, Counter
import sympy as S

# Explicit catalogue slice: diameters 5 through 12, including both parities
# of the folded families. No graph is admitted on array feasibility alone.
X = S.symbols("X")
Q = S.Rational
def P(p): return S.Poly(p, X, domain=S.QQ)
one, xx = P(1), P(X)
def bracket(n, q): return n if q == 1 else (q**n-1)//(q-1)

refs = {
    "cycle": "cycle on Z/n with steps +/-1",
    "Hamming": "words, adjacency in one coordinate",
    "Johnson": "d-subsets of an n-set, intersection size d-1",
    "halved cube": "even binary words, Hamming distance two",
    "folded cube": "binary cube modulo complementation",
    "folded Johnson": "J(2m,m) modulo complementation",
    "folded halved cube": "even binary words modulo complementation, distance-two steps",
    "Odd": "disjoint d-subsets of a (2d+1)-set",
    "doubled Odd": "containment of the middle two subset ranks of a (2m+1)-set",
    "doubled Grassmann": "containment of m- and (m+1)-spaces in F_q^(2m+1)",
    "hexagon incidence": "incidence graph of the split Cayley hexagon H(q)",
    "hexagon flags": "line graph of the incidence graph of H(q)",
    "Golay": "Brouwer-Cohen-Neumaier, Distance-Regular Graphs, §§11.3E,F,H",
}
rows = []
def add(f, param, b, c):
    b,c = tuple(b),tuple(c)
    assert len(b)==len(c)
    rows.append((f,param,b,c))

for d in range(5,13):
    for n in (2*d,2*d+1):
        add("cycle", n, [2]+[1]*(d-1), [1]*(d-1)+[2 if n==2*d else 1])
        add("halved cube", n, [comb(n-2*i,2) for i in range(d)],
            [comb(2*i,2) for i in range(1,d+1)])
        add("folded cube", n, [n-i for i in range(d)],
            list(range(1,d))+[n if n==2*d else d])
    for q in (2,3,4,5):
        add("Hamming", (d,q), [(d-i)*(q-1) for i in range(d)], range(1,d+1))
    for n in (2*d,2*d+1,2*d+2):
        add("Johnson", (n,d), [(d-i)*(n-d-i) for i in range(d)],
            [i*i for i in range(1,d+1)])
    for m in (2*d,2*d+1):
        c = [i*i for i in range(1,d+1)]
        if m==2*d: c[-1]*=2
        add("folded Johnson", m, [(m-i)**2 for i in range(d)], c)
    for n in (4*d,4*d+2):
        c = [comb(2*i,2) for i in range(1,d+1)]
        if n==4*d: c[-1]*=2
        add("folded halved cube", n, [comb(n-2*i,2) for i in range(d)], c)
    add("Odd", d+1, [d+1-(i+1)//2 for i in range(d)],
        [(i+1)//2 for i in range(1,d+1)])
    if d%2:
        m = d//2
        for q in (1,2,3,4,5,7,8,9):
            c = [bracket((i+1)//2,q) for i in range(d+1)]
            add("doubled Odd" if q==1 else "doubled Grassmann", (m,q),
                [bracket(m+1,q)-z for z in c[:-1]], c[1:])

for q in (2,3,4,5,7,8,9,11,13,16):
    add("hexagon incidence", q, [q+1]+[q]*5, [1]*5+[q+1])
    add("hexagon flags", q, [2*q]+[q]*5, [1]*5+[2])
add("Golay","shortened",[22,21,20,3,2,1],[1,2,3,20,21,22])
add("Golay","doubled truncated",[22,21,20,16,6,2,1],[1,2,6,16,20,21,22])
add("Golay","doubled",[23,22,21,20,3,2,1],[1,2,3,20,21,22,23])

def analyze(bs,cs):
    d,k=len(bs),bs[0]
    b,c=bs+(0,), (0,)+cs
    a=[k-b[i]-c[i] for i in range(d+1)]
    shells=[S.Integer(1)]
    for i in range(d): shells.append(shells[-1]*b[i]/c[i+1])
    assert min(a)>=0 and all(v.is_Integer for v in shells)
    # Isolate only within (0,k+1); in this slice theta_1 is positive.
    p,t=P(0),one
    for i in range(d+1):
        p,t=t,(xx-a[i])*t-(b[i-1]*c[i] if i else 0)*p
    roots=t.intervals(inf=0,sup=k+1,eps=Q(1,10**9))
    assert roots[-1]==((k,k),1)
    (lo,hi),mult=roots[-2]
    assert mult==1
    if lo==hi:
        h=xx-lo
    else:
        h,=[v for v,_ in t.factor_list()[1] if v.count_roots(lo,hi)==1]
    u=[one,xx.mul_ground(Q(1,k)).rem(h)]
    for i in range(1,d):
        u.append(((xx-a[i])*u[i]-c[i]*u[i-1]).mul_ground(Q(1,b[i])).rem(h))
    assert ((xx-a[-1])*u[-1]-c[-1]*u[-2]).rem(h).is_zero

    def sign(g):
        nonlocal lo,hi
        g=g.rem(h)
        if g.is_zero: return 0
        if g.degree()==0: return int(S.sign(g.LC()))
        while True:
            l=r=S.Integer(0)
            for coef in g.all_coeffs():
                v=(l*lo,l*hi,r*lo,r*hi)
                l,r=min(v)+coef,max(v)+coef
            if l>0: return 1
            if r<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[one-v for v in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    end=d if cmp(d,d-1)>=0 else d-1
    best=d//2+1
    pairs=[]
    for i in range(d//2+1,d-1):
        pairs.append((cmp(i,d-1),cmp(i,d)))
        if cmp(i,best)>0: best=i
    num,den=best**2*z[end],end**2*z[best]
    cutoff=sign(1269*num-1100*den)
    ratio=None
    if h.degree()==1:
        root=-h.TC()/h.LC()
        ratio=num.eval(root)/den.eval(root)
    # Verify the antipodal identity from the actual cosine sequence.
    anti=all(b[i]==c[d-i] for i in range(d) if i!=d//2)
    if anti:
        r=int(shells[-1]+1)
        for j in range((d+1)//2):
            assert ((r-1)*u[d-j]+u[j]).rem(h).is_zero
        if d*d<=4*r*(d-1):
            assert all(y<0 for _,y in pairs)
    return end,pairs,cutoff,ratio,best,anti

print("References/constructions:",refs,flush=True)
groups=defaultdict(list)
for f,param,b,c in rows:
    groups[f].append((param,b,c))
counts=Counter()
for f,group in groups.items():
    signs=Counter()
    wins=Counter()
    antipodal=0
    rivals=[]
    for param,b,c in group:
        e,ps,cut,ratio,j,anti=analyze(b,c)
        signs.update(ps)
        wins[len(b)-e]+=1
        counts[cut]+=1
        antipodal+=anti
        if cut>=0 or any(min(pair)>0 for pair in ps):
            rivals.append((param,j,e,ratio,cut))
    print(f, "arrays",len(group),"antipodal",antipodal,
          "winning endpoint (offset from d)",dict(wins),
          "interior sign pairs",dict(signs),"at/above 1100/1269",rivals,flush=True)
print("Total arrays:",len(rows),"distinct:",len({(b,c) for _,_,b,c in rows}),
      "best-interior/best-endpoint versus 1100/1269:",dict(counts))
```

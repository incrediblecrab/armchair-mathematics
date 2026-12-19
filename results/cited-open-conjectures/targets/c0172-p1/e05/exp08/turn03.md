```python
from itertools import product
from collections import Counter

C = range(4)
I = range(5)
filled = {0, 2}
def text(w): return "".join(map(str,w))
def canonical(w): return tuple(dict.fromkeys(w).keys()) == tuple(range(len(set(w))))

# Remove both F interiors. Keep all their boundary edges, but do not
# assume b-c, P-Q, or ANY contribution from a deleted vertex.
# Interface promise for a completed F disk: all its interior stars hold,
# and b,c are each outside {P,Q}. They need not differ from one another.
N = {v:set() for v in range(26)}
def edge(v,w):
    N[v].add(w)
    N[w].add(v)
def tip(i,j): return 5+4*i+j
for i in I:
    a,b,c,d = [tip(i,j) for j in range(4)]
    for v in (a,b,c,d):
        edge(i,v)
        edge((i+1)%5,v)
    edge(a,b)
    edge(c,d)
    if i not in filled: edge(b,c)
    edge(d,tip((i+1)%5,3))
    edge(d,25)
cone = [(25,tip(i,3),tip((i+1)%5,3)) for i in I]
shoulders = [(i,tip((i-1)%5,3),tip(i,3)) for i in I]

def check(p,d,h,choices):
    col = list(p) + [None]*20 + [h]
    for i in I:
        P,Q = p[i],p[(i+1)%5]
        X,Y = sorted(set(C)-{P,Q})
        if i in filled:
            t = choices[i//2]
            b,c = (X,Y)[t//2],(X,Y)[t%2]
            a = Y if b==X else X
        else:
            a,b,c = P,X,Y
        col[tip(i,0):tip(i,0)+4] = [a,b,c,d[i]]
    seen = [{col[w] for w in N[v]} for v in N]
    assert all(len(s)>=min(len(N[v]),3) for v,s in enumerate(seen))
    assert all(len({col[v] for v in t})==3 for t in cone)
    return seen

words = [p for p in product(C,repeat=5) if canonical(p) and all(p[i]!=p[i-1] for i in I)]
caps = [(d,h) for h in C for d in product(C,repeat=5)
        if all(len({h,d[i-1],d[i]})==3 for i in I)]
tot = 0
for p in words:
    good = [(d,h) for d,h in caps if all(d[i] not in (p[i],p[i+1]) for i in filled)]
    sh = []
    for d,h in good:
        if all(len({p[i],d[i-1],d[i]})==3 for i in I):
            sh.append((h,text(d)))
        for choices in product(range(4),repeat=2):
            check(p,d,h,choices)
            tot += 1
    h,ds = sh[0]
    d = tuple(map(int,ds))
    masks = [check(p,d,h,t) for t in product(range(4),repeat=2)]
    centers = [(i,text(sorted(set.intersection(*(m[i] for m in masks)))))
               for i in I if p[i-1]==p[(i+1)%5]]
    print(text(p), "robust caps",len(good),"rainbow shoulders (h,d)",sh,
          "colors guaranteed at repeated centers, ignoring F interiors",centers)
print("independent skeleton/attachment-boundary checks:",tot)

# Decode the full 56-vertex certificate independently of the SAT ordering.
# Triangle guards of the two F copies are present and all colored 0.
A={v:set(s) for v,s in N.items()}
col=dict(enumerate((0,1,0,1,2)))
col[25]=1
def link(u,v):
    A.setdefault(u,set()).add(v)
    A.setdefault(v,set()).add(u)
def tri(x,y,z):
    link(x,y); link(y,z); link(z,x)
for i,s in enumerate(("0232","1233","0232","1030","2133")):
    for j,k in enumerate(map(int,s)):
        col[tip(i,j)]=k
for i in sorted(filled):
    f={0:i,2:tip(i,1),8:i+1,3:tip(i,2)}
    for j in (1,4,5,6,7):
        f[j]=(i,"F",j)
    for j,k in enumerate(map(int,"032320021")):
        assert col.setdefault(f[j],k)==k
    for s in ("016","024","046","146","248","357","358","578"):
        tri(*(f[int(j)] for j in s))
    for j,(s,k) in enumerate((("0173",1),("1487",0))):
        u,x,v,y=(f[int(c)] for c in s)
        z=(i,"mid",j)
        col[z]=k
        for pole in (u,v):
            for l,r in ((x,z),(z,y)):
                tri(pole,l,r)
                g=(i,"guard",j,pole,l)
                col[g]=0
                for a in (pole,l,r): link(g,a)
seen={v:{col[w] for w in ns} for v,ns in A.items()}
assert all(len(s)>=min(3,len(A[v])) for v,s in seen.items())
assert all(len({col[v] for v in t})==3 for t in cone+shoulders)
print("full certificate:",len(A),sum(map(len,A.values()))//2,
      "neighbor counts",dict(sorted(Counter(map(len,seen.values())).items())),
      "pole masks",[text(sorted(seen[i])) for i in I])
```

```python
from itertools import combinations, product
from collections import Counter
from math import comb

def m(s): return sum(1 << (int(c)-1) for c in s)
def sub(f,g): return f&g == f
def lab(f): return ".".join(str(i+1) for i in range(f.bit_length()) if f>>i&1)
E=255
pts=[1<<i for i in range(8)]
pairs=[17<<i for i in range(4)]
NB={x|y for x,y in combinations(pairs,2)}-{m('1357')}
def rank(f): return min(4,f.bit_count())-int(f in NB)
R={f:rank(f) for f in range(256)
   if all(rank(f|p)>rank(f) for p in pts if not f&p)}
L=[f for f in R if R[f]==2]
H=[f for f in R if R[f]==3]
T=m('1256')
p=m('5')

# A rank-three interval obstruction using only Definition 1.1.
# Remove the compulsory mass on each atom. If A is the remaining total
# and t_J the remaining demands of the rank-two flats J, [p,E] requires
# w_i>=0, sum w_i=A, sum_{i<J} w_i>=t_J. On [i,E], the intermediate
# flats partition E-i, so sum_{J>i} t_J<=A (each other atom appears once).
# On [p,J], t_J>=0. Multiplication and summation require sum t_J^2<=A^2.
def surface(S,h,u,g):
    assert S[g]-S[u]==3
    atoms={i:h[i]-h[u] for i in S if S[i]==S[u]+1 and sub(u,i) and sub(i,g)}
    A=h[g]-h[u]-sum(atoms.values())
    t={j:h[j]-h[u]-sum(z for i,z in atoms.items() if sub(i,j))
       for j in S if S[j]==S[u]+2 and sub(u,j) and sub(j,g)}
    for i in atoms:
        others=tuple(k for k in atoms if k!=i)
        above=[j for j in t if sub(i,j)]
        assert all(sum(sub(k,j) for j in above)==1 for k in others)
        assert A-sum(t[j] for j in above)==h[g]-h[i]-sum(h[j]-h[i] for j in above)
    return A,{j:z for j,z in t.items() if z},A*A-sum(z*z for z in t.values())

def heights(four,two,extra):
    four=set(map(m,four.split())); two=set(map(m,two.split())); extra=set(map(m,extra.split()))
    return {f:(12 if r==4 else (10 if f==T else 4*any(sub(l,f) for l in four)+
               2*int(f in extra or any(sub(l,f) for l in two))) if r==3 else
               4*(f in four)+2*(f in two)) for f,r in R.items()}
def vp(h):
    v=12**3-sum(h[f]**3 for f in H)
    P=comb(11,3)-sum(comb(h[f],3) for f in H)
    for l in L:
        t=h[l]; above=[h[f] for f in H if sub(l,f)]
        d=12+(len(above)-1)*t-sum(above)
        v+=(len(above)-1)*t**3-3*d*t*t
        P+=(1-d)*comb(t,2)+(len(above)-1)*comb(t,3)
    return v,P

def extend_planes(planes):
    C=set(map(m,planes.split()))|{E}
    assert all(R[f]==3 for f in C-{E})
    assert all(R[f&g]<2 for f,g in combinations(C-{E},2))
    S={}
    for f,r in R.items():
        if f in C: S[f|256]=r
        else:
            S[f]=r
            if not any(sub(f,g) and R[g]==r+1 for g in C): S[f|256]=r+1
    return S

extra=['1458 245','1458 258','157 245','157 258','1458 257']
for x in extra:
    h=heights('15 16 25 26','36 37',x)
    A,t,sq=surface(R,h,p,E)
    print("seed support; extras",x,"VP",vp(h),"residual budget",A,
          "residual plane demands",[(lab(f),b) for f,b in t.items()],"local square",sq)
    assert (A,sorted(t.values()),sq)==(4,[2]*5,-4)
    for cut in ['357 1458','356 157','356 157 245','356 157 258','356 257 1458']:
        S=extend_planes(cut); hh={f:h[f&E] for f in S}
        AA,tt,ss=surface(S,hh,p,E|256)
        assert (AA,{f&E:z for f,z in tt.items()},ss)==(A,t,sq)

extras2=[
'146 456 1458','146 456 1458 368','146 456 1458 368 678',
'146 456 1458 678','346 456 147 1458','346 456 1458','346 456 1458 178',
'346 147 467 1458 568','346 147 1458 568','346 467 1458 568',
'346 467 1458 568 178','346 1458 568','346 1458 568 178',
'456 147 467 1458','456 147 1458','456 147 1458 678','456 467 1458',
'456 467 1458 178','456 1458','456 1458 178','456 1458 178 678','456 1458 678']
counts=Counter()
for x in extras2:
    h=heights('12 15 26 56','23 37',x)
    A,t,sq=surface(R,h,p,E)
    counts[vp(h),A,sq]+=1
    assert min(t.values())>=0 and sq<0
print("other tested profiles: ((V,P), residual budget, local square) -> count",dict(counts))
print("Trace invariance: every old atom/plane closes to the same rank; a new atom")
print("has trace p and mass zero. A new plane traces p or a single old atom,")
print("so its height equals its compulsory mass and its residual demand is zero.")
```

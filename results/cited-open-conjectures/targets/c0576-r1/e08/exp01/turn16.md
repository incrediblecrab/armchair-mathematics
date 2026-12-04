```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import sympy as sp

def mask(s): return sum(1 << (int(x)-1) for x in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1) or 'empty'
def union(seq):
    z=0
    for s in seq:z |= s
    return z

A,B=map(mask,('15','37'))
E=255
pt=[1<<i for i in range(8)]
pairs=list(map(mask,('15','26','37','48')))
nonbases={s|t for s,t in combinations(pairs,2) if s|t!=A|B}
bases=[s for s in range(256) if s.bit_count()==4 and s not in nonbases]
rank=[max((s&t).bit_count() for t in bases) for s in range(256)]
flats=[s for s in range(256) if all(rank[s|p]>rank[s] for p in pt if not sub(p,s))]
proper=[s for s in flats if s not in (0,E)]
ints=[(l,g,[s for s in flats if s!=l and s!=g and sub(l,s) and sub(s,g)])
      for l,g in product(flats,repeat=2) if l!=g and sub(l,g)]
assert len(ints)==477
edge=list(map(mask,('37','36','27','26')))
core=mask('2367')
def hf(s):return sum(sub(e,s) for e in edge)-2*sub(core,s)
def hres(s):return 3*(hf(s)-sub(B,s))
print('Proposed residual for both fractional windows: a_R, marked heights, nonzero proper heights:',
      hres(E),hres(A),hres(B),[(name(s),hres(s)) for s in proper if hres(s)])
assert (hres(E),hres(A),hres(B))==(3,0,0)

for label,h in [('F',hf),('Y15',lambda s:int(sub(A,s))),('Y37',lambda s:int(sub(B,s)))]:
    hist=Counter()
    for l,g,mid in ints:
        d=h(g)-h(l)
        assert d>=0
        atoms=[p for p in pt if sub(p,g^l)]
        assert any(all(sum(sub(p,s) for p in w)>=h(s)-h(l) for s in mid)
                   for w in combinations_with_replacement(atoms,d))
        hist[d]+=1
    print(label,'integer-witness interval counts by total weight:',sorted(hist.items()))

# Find a necessary condition on v that is independent of u, using an
# actual interval partition, not a bound from the enforced mark ordering.
cuts=[]
for l,g,mid in ints:
    def walk(rest,path):
        if not rest:
            def slack(h):return h(g)-h(l)-sum(h(s)-h(l) for s in path)
            a=slack(lambda s:int(sub(A,s)))
            b=slack(lambda s:int(sub(B,s)))
            c=slack(hres)
            if a==0 and b>0:cuts.append((Fraction(-c,b),len(path),l,g,path))
            return
        i=rest&-rest
        for s in mid:
            z=s^l
            if z&i and sub(z,rest):walk(rest^z,path+(s,))
    walk(g^l,())
best=max(x[0] for x in cuts)
_,_,l,g,path=min(x for x in cuts if x[0]==best)
print('sharp partition lower bound v >=',best,'from interval',name(l),name(g),
      'and partition flats',tuple(map(name,path)))
assert best==3

# Compute (3F+uY_A+wY_B)^3 directly from (1.1).
@lru_cache(None)
def deg(m):
    if any(not (sub(s,t) or sub(t,s)) for s,t in combinations(m,2)):return 0
    distinct=sorted(set(m),key=lambda s:rank[s])
    if len(distinct)==3:return 1
    s=next(s for s in distinct if m.count(s)>1)
    chain=[0]+distinct+[E]; n=chain.index(s)
    i=chain[n-1]^s;i&=-i
    j=chain[n+1]^s;j&=-j
    rest=list(m);rest.remove(s)
    return -sum(k*deg(tuple(sorted(rest+[t]))) for t in proper if t!=s
                if (k:=int(sub(i,t))-int(sub(j,t))))
def y(s):return {g:int(sub(pt[0],g))-int(sub(s,g)) for g in proper}
f={g:sum(y(e)[g] for e in edge)-2*y(core)[g] for g in proper}
classes=(f,y(A),y(B))
triples={}
for i,j,k in combinations_with_replacement(range(3),3):
    triples[i,j,k]=sum(x*v*z*deg(tuple(sorted((s,t,g)))) for s,x in classes[i].items() if x
                       for t,v in classes[j].items() if v for g,z in classes[k].items() if z)
print('nonzero degree-three products in F,Y_A,Y_B:',{k:x for k,x in triples.items() if x})
u,w=sp.symbols('u w')
coef=[3,u,w]
V=sp.factor(sum(coef[i]*coef[j]*coef[k]*triples[tuple(sorted((i,j,k)))]
                for i,j,k in product(range(3),repeat=3)))

# Independent simplicial K-ring evaluation using Hall-Rado on every submultiset.
labels=edge+[core,A]
exponents=[3+w,3,3,3,-6,u]
chi=0
for k in range(4):
    accepted=0
    for m in combinations_with_replacement(range(len(labels)),k):
        if not all(rank[union(labels[i] for i in j)]>len(j)
                   for d in range(1,k+1) for j in combinations(m,d)):continue
        accepted+=1
        chi+=(-1)**k*sp.prod(sp.prod(exponents[i]-a for a in range(d))/sp.factorial(d)
                              for i,d in Counter(m).items())
    print('K monomial degree and number accepted:',k,accepted)
P=sp.factor(-chi)
print('w=v-3; V =',V,'; P =',P)
assert sp.expand(V-18*u*w)==sp.expand(P-2*(u-1)*(w-1))==0
for t in (2,3):
    lo=3+Fraction(1,18*t);hi=4-Fraction(1,2*(t-1))
    print('u',t,'exact projected real interval (nef, V>=1 and polynomial P<=-1):',
          lo,hi,'integers:',list(range(-(-lo.numerator//lo.denominator),hi.numerator//hi.denominator+1)),
          'at next integer v=4:',(V.subs({u:t,w:1}),P.subs({u:t,w:1})))
```

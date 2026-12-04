```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb

def m(s): return sum(1 << (int(i)-1) for i in s)
def lab(f): return ''.join(str(i+1) for i in range(8) if f>>i&1)
def sub(f,g): return f&g==f
E=255
pts=[1<<i for i in range(8)]
pairs=[17<<i for i in range(4)]
NB={x|y for x,y in combinations(pairs,2)}-{m('1357')}
def rank(f): return min(4,f.bit_count())-int(f in NB)
R={f:rank(f) for f in range(256)
   if all(rank(f|p)>rank(f) for p in pts if not p&f)}
L=[f for f in R if R[f]==2]
H=[f for f in R if R[f]==3]
T=m('1256')
four=set(map(m,'12 15 26 56'.split()))
two=set(map(m,'23 37'.split()))
b={l:4*(l in four)+2*(l in two) for l in L}
forced={f for f in H if any(sub(l,f) for l in two)}
def heights(extra):
    return {f:(12 if f==E else (10 if f==T else
           4*any(sub(l,f) for l in four)+2*int(f in forced or f in extra))
           if R[f]==3 else b.get(f,0)) for f in R}
def VP(h):
    v=12**3-sum(h[f]**3 for f in H)
    p=comb(11,3)-sum(comb(h[f],3) for f in H)
    for l,t in b.items():
        above=[f for f in H if sub(l,f)]
        k=len(above); d=12+(k-1)*t-sum(h[f] for f in above)
        v+=(k-1)*t**3-3*d*t*t
        p+=(1-d)*comb(t,2)+(k-1)*comb(t,3)
    return v,p

# Stabilizer after fixing the tallest plane and both line-height supports.
group=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        perm=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        q=tuple(sum(perm[i] for i in range(8) if f>>i&1) for f in range(256))
        if q[T]==T and {q[l] for l in four}==four and {q[l] for l in two}==two:
            group.append(q)

additional=[
'146 456 1458','146 456 1458 368','146 456 1458 368 678',
'146 456 1458 678','346 456 147 1458','346 456 1458','346 456 1458 178',
'346 147 467 1458 568','346 147 1458 568','346 467 1458 568',
'346 467 1458 568 178','346 1458 568','346 1458 568 178',
'456 147 467 1458','456 147 1458','456 147 1458 678','456 467 1458',
'456 467 1458 178','456 1458','456 1458 178','456 1458 178 678','456 1458 678']
cores=[set(map(m,s.split())) for s in additional]

def residual_disjoint_failures(h):
    failed=[]
    for u in R:
        for g in R:
            if not sub(u,g) or R[g]-R[u]<2: continue
            atoms=[f for f in R if sub(u,f) and sub(f,g) and R[f]==R[u]+1]
            lower=sum(h[f]-h[u] for f in atoms)
            rows=[]
            for f in R:
                if not (sub(u,f) and sub(f,g) and R[u]+1<R[f]<R[g]): continue
                need=h[f]-h[u]-sum(h[a]-h[u] for a in atoms if sub(a,f))
                if need>0: rows.append((f^u,need))
            @lru_cache(None)
            def pack(rem):
                return max((t+pack(rem^s) for s,t in rows if sub(s,rem)),default=0)
            demand=lower+pack(g^u)
            if demand>h[g]-h[u]: failed.append((u,g,demand))
    return failed

p=m('5')
prototype=tuple(map(m,'1256 456 1458 357 235'.split()))
def cut(h):
    for q in group:
        u=q[p]; planes=[q[f] for f in prototype]
        assert all(R[f]==3 and sub(u,f) for f in planes)
        for tri in combinations(planes,3):
            # Two old planes force their shared old line in every extension;
            # that line and the third plane force the old point.
            assert any(R[f&g]==2 and f&g&k==u and rank((f&g)|k)==4
                       for f,g,k in permutations(tri))
        demand2=sum(h[f]-h[u] for f in planes)
        if demand2>2*(h[E]-h[u]):
            return lab(u),tuple(map(lab,planes)),demand2
    raise AssertionError("no extension-proof cut")

freq,passing,certs=Counter(),Counter(),Counter()
for extra in cores:
    h=heights(extra)
    vp=VP(h)
    freq[vp]+=1
    proof=cut(h)
    certs[proof]+=1
    bad=residual_disjoint_failures(h)
    if not bad:
        passing[vp]+=1
        print("passes residual disjoint tests",sorted(map(lab,extra)),vp,
              "fixed-support orbit size",len({tuple(sorted(q[f] for f in extra)) for q in group}))
print("all 22 profiles",dict(freq),"passed residual disjoint",dict(passing))
for (u,planes,demand2),n in certs.items():
    print("extension-proof certificate:",n,"profiles; point",u,
          "planes",planes,"twice demand",demand2,"twice budget",24)
```

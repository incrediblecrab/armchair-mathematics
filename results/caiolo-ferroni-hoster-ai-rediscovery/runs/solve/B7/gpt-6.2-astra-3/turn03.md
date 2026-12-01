```python
from pathlib import Path
src = '''
# Lower-interval augmented polynomials; the inverse in Prop. 4.6 only uses ranks.
def fh_from(lowers,r):
    a=[0]*(r+1)
    b=[0]*r
    for j,c,f in lowers:
        gap=r-j
        w=c*(-1)**(gap+1)
        for k,t in enumerate(f):
            v=w*t
            a[k]+=v
            if k+gap+1<=r:a[k+gap+1]-=v
            if k<r:b[k]+=v
            if k+gap<r:b[k+gap]-=v
    for k in range(1,r+1): a[k]+=a[k-1]
    for k in range(1,r): b[k]+=b[k-1]
    return tuple(a),tuple(b)

@lru_cache(None)
def component_sub(n,q,d,j):
    return tuple((i,gb(n if j==d else j,i,q)) for i in range(j))+((j,1),)

@lru_cache(None)
def sum_f(parts):
    # parts (n,q,d): full product of truncated q-geometries (including Boolean).
    r=sum(d for n,q,d in parts)
    if r==0:return (1,)
    return sum_fh(parts,r)[0]
@lru_cache(None)
def sum_fh(parts,r):
    lower=[]
    for p in product(*(component_sub(n,q,d,d) for n,q,d in parts)):
        j=sum(i for i,c in p)
        if j>=r:continue
        c=prod(c for i,c in p)
        v=tuple(sorted((n if i==d else i,q,i) for (n,q,d),(i,c0) in zip(parts,p) if i))
        lower.append((j,c,sum_f(v)))
    return fh_from(lower,r)

def fast_h(parts,r):return sum_fh(tuple(sorted(parts)),r)[1]
def rootinfo(g):
    v=np.array([float(i/max(g)) for i in g])
    roots=np.roots(v[::-1])
    return max(abs(roots.imag),default=0),roots
'''
p=Path("dual_search.py");p.write_text(p.read_text()+src)
from dual_search import *
best=(1e10,None); tried=0
for r in range(5,12):
 for d in range(2,r+1):
  for q in (2,5,31,257):
   for m in set([max(1,r-d),r,4*r,q,q*q,q**max(1,(d-1)//2)]):
    if d+m<r:continue
    for t in (min(r,m),min(m,max(1,r-d)),min(m,3)):
     if d+t<r:continue
     parts=((d,q,d),(m,1,t))
     h=fast_h(parts,r);g=gamma(h);im,roots=rootinfo(g);tried+=1
     if im>1e-5:
      print("Candidate",r,parts,g,roots);raise SystemExit
     roots=sorted(abs(i.real) for i in roots)
     s=min((b/a for a,b in zip(roots,roots[1:])),default=1e10)
     if s<best[0]:best=s,(r,parts,g)
print("families tried",tried,"closest gamma-root ratio",best)
```

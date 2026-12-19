```python
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import comb

@cache
def ci(v,q):
    u=(1,)
    for d in [2]*q+[3]*(v-q):
        u=tuple(sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1))
    return u

def trim(h):
    j=len(h)
    while j and h[j-1]==0: j-=1
    return tuple(h[:j])

def get(h,i): return h[i] if i<len(h) else 0
def under(h,c): return all(x<=get(c,i) for i,x in enumerate(h))

@cache
def mac(i,n):
    if i==0: return 5 if n else 0
    z=0
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        z+=comb(t+1,j+1); n-=comb(t,j)
    return z

def eff(h,v,q):
    e=get(h,1); n=get(h,2)
    a=next(j for j in range(e+1) if comb(e-j+1,2)<=n)
    return e,max(q-v+e,a)

@cache
def fit(h,v,q):
    u=ci(v,q); D=len(u)-1
    if len(h)>len(u) or any(x<0 for x in h) or not under(h,u): return False
    dual=trim(tuple(U-get(h,D-i) for i,U in enumerate(u)))
    for a in (h,dual):
        if not a: continue
        if a[0]!=1 or any(a[i+1]>mac(i,n)-int(i>=2 and n>0)
                           for i,n in enumerate(a[:-1])): return False
        ev=eff(a,v,q)
        if ev!=(v,q) and not fit(a,*ev): return False
    return True

# Four independently selectable principal-row tests, all working recursively:
# 0 = symmetry and quotient/link only; 1 adds linear colon / section;
# 2 adds rank drops for the linear multiplication family;
# 3 also splits a space of quadrics into regular-pair / common-factor cases.
@cache
def singles(v,q,s,mode):
    u=ci(v,q)
    if s>=len(u): return frozenset()
    if s<=1: return frozenset([(1,)*(s+1)])
    ans=set()
    for mid in product(*(range(1,min(u[i],u[s-i])+1) for i in range(1,s//2+1))):
        a=(1,)+mid
        h=a+(a[::-1] if s%2 else a[-2::-1])
        if not fit(h,v,q): continue
        ev=eff(h,v,q)
        if ev!=(v,q):
            if h in singles(*ev,s,mode): ans.add(h)
            continue
        if mode:
            ys=[y for y in singles(v,q,s-1,mode) if under(y,h) and
                fit(trim(tuple(x-z for x,z in zip(h,(0,)+y))),v-1,max(0,q-1))]
            if not ys: continue
            if mode>=2:
                for i in range(1,(s-1)//2+1):
                    r=min(y[i] for y in ys)-1
                    cd=comb(h[i]-r+1,2) if 2*i==s-1 else (h[i]-r)*(h[i+1]-r)
                    if cd<v: break
                else: i=None
                if i is not None: continue
            N=comb(v+1,2)-get(h,2)
            if mode>=3 and q<2 and N>=2 and h not in singles(v,2,s,mode) and min(y[1] for y in ys)>v-N:
                continue
        ans.add(h)
    return frozenset(ans)

def bounded(mx,n):
    if not mx:
        yield (); return
    for i in range(min(mx[0],n)+1):
        for tail in bounded(mx[1:],n-i):
            yield (i,)+tail

@cache
def subj(x,g):
    return min(x)>=0 and fit(trim(x),5,1) and fit(trim(x),*eff(g,5,1))

@cache
def pair(h,f,g):
    df=tuple(a-b for a,b in zip(h,f))
    dg=tuple(a-b for a,b in zip(h,g))
    ov=tuple(b-a for b,a in zip(g,df))
    return subj(df[::-1],g) and subj(dg[::-1],f) and subj(ov,f) and subj(ov,g)

def feasible(h,G):
    for f in G:
        if not under(f,h) or not pair(h,f,f): continue
        ranks=[i for i in range(1,4) if h[i]==h[6-i]==f[i]]
        if all(any(g[i]<f[i] and under(g,f) and pair(h,f,g) for g in G) for i in ranks):
            return f

for mode in range(4):
    G=singles(5,1,6,mode)
    allh=set()
    for f in G:
        budget=45-sum(f)-1
        if budget<0: continue
        for delta in bounded(f[1:-1],budget):
            allh.add(tuple(x+y for x,y in zip(f,(0,)+delta+(1,))))
    passed={}
    before=Counter()
    for h in sorted(allh):
        if not fit(h,5,1): continue
        if any(under(f,h) and pair(h,f,f) for f in G): before[sum(h)]+=1
        f=feasible(h,G)
        if f: passed[h]=f
    print("mode",mode,"singles",len(G),"before pencil rank drop",sorted(before.items()),
          "after",sorted(Counter(map(sum,passed)).items()),flush=True)
    if not any(sum(h)<45 for h in passed):
        print("sharp rows:",sorted(passed.items()))
        print("generic principal rows of length <45:",sorted(f for f in G if sum(f)<45))
        break

box=list(product(range(2),range(3),range(3),range(3),range(3)))
cubs=[e for e in box if sum(e)==3]
mult={e:{m for m in box if under(e,m)} for e in cubs}
for e,f in combinations(cubs,2):
    c=Counter(sum(m) for m in mult[e]|mult[f])
    h=tuple(c[9-i] for i in range(7))
    assert fit(h,5,1) and feasible(h,G)
e,f=(1,2,0,0,0),(1,1,1,0,0)
c=Counter(sum(m) for m in mult[e]|mult[f])
h=tuple(c[9-i] for i in range(7))
print("mixed control: exponents, principal sizes, overlap, row, sum:",
      e,f,len(mult[e]),len(mult[f]),len(mult[e]&mult[f]),h,sum(h))

box=list(product(range(3),repeat=5))
cub=sorted((e for e in box if sum(e)==3),reverse=True)
mask=[sum(1<<j for j,m in enumerate(box) if under(e,m)) for e in cub]
size=Counter()
def seven(pos,k,union):
    if k==0:
        size[union.bit_count()]+=1; return
    for i in range(pos,len(cub)-k+1):
        seven(i+1,k-1,union|mask[i])
seven(0,7,0)
assert sum(size.values())==comb(30,7)
print("pure monomial septuples: total, minimum ideal length, multiplicity, lex length:",
      sum(size.values()),min(size),size[min(size)],len(set().union(*[
          {m for m in box if under(e,m)} for e in cub[:7]])))
```

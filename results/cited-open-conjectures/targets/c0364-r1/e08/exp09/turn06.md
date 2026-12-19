```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement, product
from operator import add, sub
import time

start=time.monotonic()
def sec(): return round(time.monotonic()-start,1)
def plus(a,b): return bytes(map(add,a,b))
def minus(a,b): return bytes(map(sub,a,b))

@lru_cache(maxsize=60000)
def rowopts(u,d):
    t=d-u[-1]
    if not 0<=t<=u[0]-u[-1]: return ()
    r=len(u)
    out=[]
    x=[0]*r
    x[-1]=u[-1]
    def gen(j,left):
        if j==r-1:
            if not left:
                out.append((tuple(u[k]-x[k] for k in range(r-1)),
                            bytes(x),tuple(accumulate(x))))
            return
        for a in range(max(0,left-u[j+1]+u[-1]),min(left,u[j]-u[j+1])+1):
            x[j]=a
            gen(j+1,left-a)
    gen(0,t)
    return tuple(out)

def tableaux(b,cap):
    l,m,n=b[:8],b[8:16],b[16:]
    d=tuple(y-x for x,y in zip(l,n))
    if min(d)<0 or sum(d)!=sum(m): return []
    pref=tuple(accumulate(d))
    rows=[None]*8
    out=[]
    def visit(i,u,below):
        if i<0:
            out.append(b''.join(rows))
            return len(out)>=cap
        g=l[i]-l[i+1] if below else 0
        if below and below[0]>g: return False
        s=0
        for j in range(i):
            s+=u[j]
            if s<pref[j]: return False
        need=tuple(below[k+1]-g for k in range(i)) if below else ()
        for prev,w,c in rowopts(u,d[i]):
            if any(c[k]<y for k,y in enumerate(need)): continue
            rows[i]=w
            if visit(i-1,prev,c): return True
        return False
    visit(7,tuple(m),())
    return out

@lru_cache(maxsize=350000)
def f4(b): return len(tableaux(b,4))

def delta2(b): return sum(b[:2])+sum(b[8:10])-sum(b[16:18])
R=sorted({bytes([int(i<a) for i in range(8)]+[int(i<b) for i in range(8)]
                +[int(i<k)+int(i<a+b-k) for i in range(8)])
          for a in range(8) for b in range(8) if a+b
          for k in range(max(0,a+b-8),min(a,b)+1)})
Z=[b for b in R if delta2(b)==0]
O=[b for b in R if delta2(b)==1]
root2={b for a in Z for c in O for b in (plus(a,c),) if f4(b)==2}
inherited={plus(a,z) for a in root2 for z in Z}
zz={plus(a,b) for a,b in combinations_with_replacement(Z,2)}
all3={plus(a,b) for a in zz for b in O}
catalog=sorted(root2|{b for b in all3-inherited if f4(b)==2})
assert len(catalog)==3515
groups=defaultdict(list)
for a in catalog:
    p,q=sorted(tableaux(a,3))
    groups[bytes(y-x+64 for x,y in zip(p,q))].append(a)

# Search the effective boundary order, NOT merely sums of our Pieri rays.
# C divides A if both C and A-C have an LR tableau. Adjacent partition
# gaps of C are bounded by those of A. Trace determines the last nu part.
@lru_cache(None)
def subparts(a):
    gaps=[a[i]-a[i+1] for i in range(7)]
    out=[]
    for g in product(*(range(1+x) for x in gaps)):
        p=bytes(tuple(accumulate(g[::-1]))[::-1]+(0,))
        out.append((p,sum(p)))
    return tuple(out)

core={}
all_divisors={}
for a in catalog:
    nu_by=defaultdict(list)
    for n,s in subparts(a[16:]):
        nu_by[s%8].append((n,s))
    divisors=set()
    for l,sl in subparts(a[:8]):
        for m,sm in subparts(a[8:16]):
            h=sl+sm
            for n,sn in nu_by[h%8]:
                k=(h-sn)//8
                if not 0<=k<=a[-1]: continue
                c=l+m+bytes(x+k for x in n)
                if f4(c)!=2: continue
                e=minus(a,c)
                if f4(e)>0:
                    assert f4(e)==1
                    divisors.add(c)
    assert a in divisors
    # A least two-divisor is stronger than a uniquely smallest size.
    sz=min(sum(c[16:]) for c in divisors)
    least=[c for c in divisors if sum(c[16:])==sz]
    assert len(least)==1
    c=least[0]
    for d in divisors:
        assert all(x>=y for x,y in zip(d,c))
        r=minus(d,c)
        assert all(r[j+i]>=r[j+i+1] for j in (0,8,16) for i in range(7))
        assert f4(r)==1
    core[a]=c
    all_divisors[a]=len(divisors)
print("fibers",len(catalog),"distinct least exact-two divisors",len(set(core.values())),
      "number not in ray catalog",len(set(core.values())-set(catalog)),
      "two-divisors per fiber",sorted(Counter(all_divisors.values()).items()),
      "seconds",sec(),flush=True)

classes=Counter()
Q={}
for g in groups.values():
    for a,b in combinations_with_replacement(g,2):
        B=plus(a,b)
        count=f4(B)
        assert count>=3
        classes[(count,core[a]==core[b])]+=1
        if count==3:
            assert core[a]==core[b]
            Q.setdefault(B,(a,b,core[a]))
print("pair counts by (base count capped at four, same least divisor)",
      sorted(classes.items()),"distinct exact-three sums",len(Q),"seconds",sec(),flush=True)

# For B=2C+E with E feasible and c(B)=3, D=C+E has c(D)=2:
# verify directly here, and verify 2D-B=E. This is a linear-growth
# certificate: translate the MB fiber into 2MD and use the c=2 theorem.
stretch=Counter()
target=bytes([6,6,6,3,0,0,0,0,6,6,6,3,0,0,0,0,12,10,8,6,4,1,1,0])
for B,(a,b,c) in Q.items():
    E=plus(minus(a,c),minus(b,c))
    D=plus(c,E)
    assert plus(c,D)==B and plus(B,E)==plus(D,D)
    assert f4(E)==1 and f4(D)==2
    pts=tableaux(plus(B,B),7)
    stretch[len(pts)]+=1
    if B==target:
        def fmt(x): return [tuple(x[j:j+8]) for j in (0,8,16)]
        print("previously nonabsorbed example; A,A',B,C,D,E",
              [fmt(x) for x in (a,b,B,c,D,E)],
              "base counts",[f4(x) for x in (a,b,B,c,D,E)],
              "B tableaux",[p.hex() for p in tableaux(B,4)],
              "2B tableaux",[p.hex() for p in pts],flush=True)
print("all distinct base-three sums: doubled counts (cap seven)",sorted(stretch.items()),
      "seconds",sec(),flush=True)
```

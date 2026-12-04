```python
from itertools import combinations, product
from collections import Counter
from math import comb

E=255
def sub(x,y): return x&y==x
def primal(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1:v|={w^i for w in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+primal(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|1<<i] for i in range(8) if not f>>i&1)]
P,L,R,H=[[f for f in fl if rk[f]==k] for k in range(1,5)]
def C(t,k):
    n=1
    for j in range(k):n=n*(t-j)//(j+1)
    return n

# If c>=5, every external hyperplane has b<=8-c<=3 by
# [l intersect H,E]. Every external rank-three flat either spans l
# (then y<=7-c by a curve cut) or lies in a common hyperplane
# (then y<=h-c). If h-c<=1 all other lines have height <=1.
# Consequently the exact entire Euler polynomial lives on the star of l.
def scan(l,c,h):
    rs=[r for r in R if sub(l,r)]
    hh=[b for b in H if sub(l,b)]
    idx=[[j for j,r in enumerate(rs) if sub(r,b)] for b in hh]
    u=[0]*len(rs)
    hist=Counter(); ex={}
    def outer(j,left):
        if j<len(rs):
            for a in range(min(left,h-c)+1):
                u[j]=a;outer(j+1,left-a)
            return
        base=[c+sum(u[j] for j in ix) for ix in idx]
        if max(base)>h:return
        # The gap-two cuts [r,E] are precisely
        # sum_{b containing r} (z_b-base_b) <= left.
        cap=[left]*len(rs)
        # Hyperplane heights outside this star can be set to zero for
        # evaluating Q, not for asserting nefness.
        const=35
        for j,r in enumerate(rs):
            for k in range(3,c+u[j]+1):
                const+=comb(k-1,2)*(k-7+sum(base[i]-k for i,ix in enumerate(idx) if j in ix))
        for k in range(2,c+1):
            n=k-8+sum(c+v-k for v in u)
            const-=(k-1)*C(n+2,2)
        def local(i,b):
            ans=-C(b,4)
            for j in idx[i]:
                ans+=C(c+u[j],3)*(b-base[i])
            for k in range(2,c+1):
                d=b-k-sum(c+u[j]-k for j in idx[i])
                ans+=(k-1)*C(d,2)
            return ans
        cost=[[local(i,base[i]+v) for v in range(h-base[i]+1)] for i in range(len(hh))]
        w=[0]*len(hh)
        def inner(i,q,mx):
            if i==len(hh):
                if mx!=h:return
                hist[q]+=1
                if q<0 and q not in ex:ex[q]=(tuple(u),tuple(w))
                return
            for v in range(1+min(h-base[i],*(cap[j] for j in idx[i]))):
                w[i]=v
                for j in idx[i]:cap[j]-=v
                inner(i+1,q+cost[i][v],max(mx,base[i]+v))
                for j in idx[i]:cap[j]+=v
        inner(0,const,c)
    outer(0,8-c)
    print("l,c,h",l,c,h,"exact Q histogram on star relaxation",sorted(hist.items()),
          "first negative increments (r order, H order as increasing masks)",ex,flush=True)
for h in (5,6,7):
    for c in range(max(5,h-1),h+1):
        for l in (3,129):scan(l,c,h)

# Prepare the other end of the search: how many heavy rank-three
# supports survive fixing a maximum hyperplane B with binary lines?
# z_r<=8-h+z_(r&B) for external r; heavy pairs sharing a hyperplane
# require y_r+y_s<=h+z_(r&s). Count orbit-free cliques for sizing.
for h in (5,6):
    for b in [next(g for g in H if g.bit_count()==5),
              next(g for g in H if g.bit_count()==4 and g&128),
              next(g for g in H if g.bit_count()==4 and not g&128)]:
        def ymax(r):
            if sub(r,b):return h
            return min(h,8-h+int(rk[r&b]>=2))
        elig=[r for r in R if ymax(r)>=3]
        a=[sum(1<<j for j,s in enumerate(elig) if j!=i and rk[r|s]==5)
           for i,r in enumerate(elig)]
        bad=[sum(1<<j for j,s in enumerate(elig) if j!=i and rk[r|s]<5 and 6>h+int(rk[r&s]>=2))
             for i,r in enumerate(elig)]
        count=Counter()
        def visit(mask,avail,k):
            count[k]+=1
            if count.total()>=250000:return
            while avail:
                bit=avail&-avail;avail^=bit;i=bit.bit_length()-1
                forbidden=bad[i];prev=mask&a[i]
                while prev:
                    t=prev&-prev;prev^=t
                    forbidden|=a[i]&a[t.bit_length()-1]
                visit(mask|bit,avail&~forbidden,k+1)
                if count.total()>=250000:return
        visit(0,(1<<len(elig))-1,0)
        print("binary-line sizing h,B",h,b,"eligible",len(elig),
              "heavy supports (capped at 250000)",sorted(count.items()),flush=True)
```



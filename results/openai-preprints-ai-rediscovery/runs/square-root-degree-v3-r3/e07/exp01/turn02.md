```python
import itertools, json, glob, os, time
from collections import Counter
import numpy as np

cat = json.load(open(sorted(glob.glob("mixed_tree_cubics_*.json"))[-1]))
def walsh(a,n):
    v = [1-2*((a>>x)&1) for x in range(1<<n)]
    for j in range(n):
        h=1<<j
        for x in range(1<<n):
            if not (x&h):
                v[x],v[x+h]=v[x]+v[x+h],v[x]-v[x+h]
    return v
def gate(a,n):
    w=walsh(a,n); supp=[s for s,c in enumerate(w) if c]
    active=0
    for s in supp: active |= s
    if active!=(1<<n)-1 or n<=1: return None
    maximal=[s for s in supp if not any(s!=t and s&t==s for t in supp)]
    return dict(a=a,n=n,w=w,top=maximal,d=max(map(int.bit_count,maximal)))
G=[]
for n in range(2,7):
    G += [g for a in cat[n] if (g:=gate(a,n))]
for n in (5,7,9,11):
    G.append(gate(sum(1<<x for x in range(1<<n) if 2*x.bit_count()>n),n))
groups=(3,3,1,1,3)
ks=list(itertools.product(*(range(v+1) for v in groups)))
def opp(k):return tuple(v-i for v,i in zip(groups,k))
half=[k for k in ks if k<opp(k)]
for h in ('eee6eee0e8808880dff0d0094000d000','ffecfeecc880c080fdb0808108008001'):
    mask=int(h,16)
    bits={k:(mask>>i)&1 for i,k in enumerate(half)}
    bits.update({opp(k):1-v for k,v in list(bits.items())})
    def key(x):
        k=[]
        for v in groups:
            k.append((x%2**v).bit_count()); x>>=v
        return tuple(k)
    a=sum(bits[key(x)]<<x for x in range(2048))
    g=gate(a,11)
    print("septic",h,g["d"],[g["w"][1<<i]//32 for i in range(11)],"maximal",len(g["top"]))
    G.append(g)
print("active gate counts",sorted(Counter((g['n'],g['d']) for g in G).items()))
def upper(pts):
    # Hull vertices of signed biases, at/above the horizontal support segment endpoints.
    hull=[]
    for x,y in sorted(pts.items()):
        while len(hull)>=2:
            a,b=hull[-2]; c,d=hull[-1]
            if (d-b)*(x-c)>(y-d)*(c-a): break
            hull.pop()
        hull.append((x,y))
    return hull
for D in (2,3,5,7,9,11):
    pts={-(1<<(D-1)):0,1<<(D-1):0,0:1<<(D-1)}
    for g in G:
        if g['d']>D: continue
        n=g['n']; w=g['w']
        x=w[0]*(1<<(D-1))//(1<<n)
        y=sum(abs(w[1<<i]) for i in range(n))*(1<<(D-1))//(1<<n)
        for t in (x,-x): pts[t]=max(pts.get(t,0),y)
    print("primitive hull",D,upper(pts))
json.dump([[g['n'],hex(g['a'])] for g in G],open("mixed_tree_active.json","w"))
```

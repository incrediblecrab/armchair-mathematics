```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt
from time import monotonic
import numpy as np

end = monotonic()+260
L = 32767
prime = bytearray(b"\1")*(L+1)
prime[:2] = b"\0\0"
for p in range(2,isqrt(L)+1):
    if prime[p]:
        prime[p*p::p] = bytes((L-p*p)//p+1)
P = [p for p in range(2,L+1) if prime[p]]

# All primes for which Pascal row m has at most 100 nonzero entries mod p.
eligible = [[] for _ in range(L+1)]
for p in P:
    for a in range(1,L//p+1):
        v,c = a,1
        while v and c<=100:
            c *= v%p+1
            v //= p
        for d in range(min(p,100//c,L-a*p+1)):
            eligible[a*p+d].append(p)

@lru_cache(384)
def lucas(m,p):
    terms = [(0,1)]
    step = 1
    while m:
        d,m = m%p,m//p
        if d:
            terms = [(k+i*step,w*comb(d,i)%p)
                     for i in range(d+1) for k,w in terms]
        step *= p
    return terms

def equations(n):
    rows = defaultdict(list)
    for t in range(4):
        m = n-t
        for p in eligible[m]:
            for h in range(t//2+1):
                half = 2*h==t
                w = Counter()
                for j,a in lucas(m,p):
                    if half and 2*j>m:
                        continue
                    w[min(h+j,n-h-j)] += a
                w = tuple(sorted((k,a%p) for k,a in w.items() if a%p))
                goal = pow(2,m-1-int(half),p)
                item = (w,goal)
                if item not in rows[p]:
                    rows[p].append(item)
    return rows

class UF:
    def __init__(self):
        self.parent = {}
        self.changes = 0

    def find(self,k):
        if k not in self.parent:
            return k,0
        r,e = self.parent[k]
        u,b = self.find(r)
        self.parent[k] = (u,b^e)
        return self.parent[k]

    def link(self,k,j,e):
        r,a = self.find(k)
        s,b = self.find(j)
        if r==s:
            assert a^b==e
        else:
            self.parent[max(r,s)] = (min(r,s),e^a^b)
            self.changes += 1

def reduced(row,p,uf):
    w,goal = row
    v = Counter()
    for k,a in w:
        r,e = uf.find(k)
        if e:
            goal -= a
            a = -a
        if r:
            v[r] += a
    return tuple(sorted((k,a%p) for k,a in v.items() if a%p)),goal%p

def possible(w,t,p):
    v = 1
    mask = (1<<p)-1
    for _,a in w:
        v |= ((v<<a)|(v>>(p-a))) & mask
        if (v>>t)&1:
            return True
    return bool((v>>t)&1)

def subs(ws,p):
    a = np.empty(1<<len(ws),dtype=np.int64)
    b = np.empty_like(a)
    a[0] = b[0] = 0
    for i,(u,v) in enumerate(ws):
        h = 1<<i
        a[h:2*h] = (a[:h]+u)%p
        b[h:2*h] = (b[:h]+v)%p
    return a,b

def join(k,ws,p,t,u,uf):
    l = len(k)//2
    a,b = subs(ws[:l],p)
    keys = a*p+b
    order = np.argsort(keys)
    keys = keys[order]
    x,y = subs(ws[l:],p)
    want = ((t-x)%p)*p + (u-y)%p
    lo = np.searchsorted(keys,want)
    hit = np.flatnonzero(keys[np.minimum(lo,len(keys)-1)]==want)
    if not len(hit):
        return False
    ll = lo[hit]
    rr = np.searchsorted(keys,want[hit],side="right")
    total = int((rr-ll).sum())
    if total<=192:
        # Project the *complete* solution set onto all pairs of bits:
        # identical or complementary truth columns give certified xor links.
        sig = [0]*len(k)
        i = 0
        for y,left,right in zip(hit.tolist(),ll.tolist(),rr.tolist()):
            for x in order[left:right].tolist():
                m = x | (y<<l)
                while m:
                    v = m & -m
                    sig[v.bit_length()-1] |= 1<<i
                    m ^= v
                i += 1
        assert i==total
        full = (1<<i)-1
        seen = {0:0,full:0}
        for z,col in zip(k,sig):
            if col==full:
                uf.link(z,0,1)
            elif col in seen:
                uf.link(z,seen[col],0)
            elif full^col in seen:
                uf.link(z,seen[full^col],1)
            else:
                seen[col] = z
    else:
        # An interval can have many matches. Mark the union, not one
        # representative; OR/AND on each projection still finds forced bits.
        cov = np.zeros(len(keys)+1,dtype=np.int32)
        np.add.at(cov,ll,1)
        np.add.at(cov,rr,-1)
        left_masks = order[np.cumsum(cov[:-1])>0]
        for offset,masks,width in ((0,left_masks,l),(l,hit,len(k)-l)):
            any1 = int(np.bitwise_or.reduce(masks))
            all1 = int(np.bitwise_and.reduce(masks))
            fixed = ((1<<width)-1) ^ (any1^all1)
            while fixed:
                v = fixed & -fixed
                uf.link(k[offset+v.bit_length()-1],0,int(bool(all1&v)))
                fixed ^= v
    return True

def test(n,widths):
    raw = equations(n)
    uf = UF()
    checked = set()
    joins = 0
    for width in widths:
        while monotonic()<end:
            before = uf.changes
            tasks = []
            for p,rows in raw.items():
                red = list(dict.fromkeys(reduced(row,p,uf) for row in rows))
                live = []
                for w,t in red:
                    if not possible(w,t,p):
                        return True,("single",p,len(w),uf.changes,joins)
                    if w:
                        live.append((dict(w),t))
                for i,(a,t) in enumerate(live):
                    choices = [({},0)] + live[i+1:]
                    for b,u in choices:
                        if max(len(a),len(b))>width:
                            continue
                        k = tuple(sorted(a.keys() | b.keys()))
                        if len(k)>width:
                            continue
                        ws = tuple((a.get(z,0),b.get(z,0)) for z in k)
                        key = (k,ws,p,t,u)
                        if key not in checked:
                            tasks.append((len(k),not bool(b),-p,key))
            tasks.sort(key=lambda z:z[:3])
            for _,_,_,key in tasks:
                if key in checked:
                    continue
                checked.add(key)
                k,ws,p,t,u = key
                joins += 1
                if not join(k,ws,p,t,u,uf):
                    return True,("join",p,len(k),uf.changes,joins)
                if uf.changes!=before:
                    break
            if uf.changes==before:
                break
    return False,("unfinished",uf.changes,joins)

# Check all inferred equalities against direct enumeration on random
# small instances, including the branch that projects many colliding masks.
from random import Random
rng = Random(52307)
for _ in range(60):
    g = rng.randrange(3,14)
    p = rng.choice([2,3,7,17,43])
    ws = [(rng.randrange(p),rng.randrange(p)) for _ in range(g)]
    t,u = rng.randrange(p),rng.randrange(p)
    sol = [m for m in range(1<<g)
           if all(sum(ws[i][d] for i in range(g) if (m>>i)&1)%p==v
                  for d,v in enumerate((t,u)))]
    uf = UF()
    assert join(list(range(1,g+1)),ws,p,t,u,uf)==bool(sol)
    for j in range(1,g+1):
        r,e = uf.find(j)
        assert all(((m>>(j-1))&1) == (e ^ (((m>>(r-1))&1) if r else 0))
                   for m in sol)

hard = [15863,20853,25509,25775,25777,28269]
tail = [n for n in range(28273,L+1,2) if not prime[n] and not prime[n-2]]
work = hard+tail
done,missing,examples = [],[],{}
for n in work:
    if monotonic()>=end:
        break
    ok,info = test(n,(12,20,27,34) if n in hard else (12,20,27,30))
    if ok:
        done.append(n)
        if n in hard:
            examples[n]=info
    else:
        missing.append(n)
    if n in hard or (len(done)+len(missing))%250==0:
        print("at",n,"result",info,"completed exclusions",len(done),flush=True)
attempted = len(done)+len(missing)
print("hard results",examples)
print("tail size",len(tail),"tail excluded",sum(n>=28273 for n in done))
print("unfinished",missing)
print("not attempted",len(work)-attempted,"first",work[attempted:attempted+1])
```

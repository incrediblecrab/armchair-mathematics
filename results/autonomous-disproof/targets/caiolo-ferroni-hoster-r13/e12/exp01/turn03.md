```python
from math import comb, gcd, lcm, sqrt, log2, floor
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
import numpy as np
import random, time

SHIFT = 512
BASE = 1 << SHIFT
MASK = BASE - 1

class Node:
    def __init__(self, parent=None, m=None, save=False):
        self.save, self.snap, self.t = save, {}, -1
        if parent is None:
            self.rank, self.off, self.aug, self.rows = 0, [], [], []
        else:
            self.rank = parent.rank + m - 1
            self.off, self.aug = parent.off[:], parent.aug[:]
            self.rows = [row[:max(0,self.rank-k)] for k,row in zip(parent.off,parent.snap[m])]
        self.off.append(self.rank)
        self.own = []
        self.aug.append(self.own)
        self.rows.append((1,))

    def through(self,t):
        assert t >= self.t
        while self.t < t:
            self.t += 1
            if self.t:
                self.rows = [tuple(a+b for a,b in zip((0,)+v,v+(0,))) if v else ()
                             for v in self.rows]
            if self.save:
                self.snap[self.t] = self.rows[:]
            rank = self.rank+self.t
            y = [0]*rank
            for k,aug,row in zip(self.off,self.aug,self.rows):
                for u,v in enumerate(row[:max(0,rank-k)]):
                    if v:
                        y[k+u] += v*aug[u]
            h = [0]
            prev = 0
            for v in y:
                new = v-h[-1]-(prev<<SHIFT)
                prev = h[-1]
                h.append(new)
            self.own.append(h[-1]+(prev<<SHIFT) if rank else 1)
            self.h = h
        return self.h

def nested_profile(n,a,b):
    q,s = b-a,n-b
    c = Counter()
    for key,v in [((a,b),1),((1,b),q),((a,a+1),s),((1,a+1),s),
                  ((1,2),2*q*s+s*(s-1))]:
        c[key] += v
    return c

def unpack(v,d):
    coeff = []
    for _ in range(d+1):
        a = v & MASK
        if a >= BASE//2:
            a -= BASE
        coeff.append(a)
        v = (v-a)>>SHIFT
    assert v == 0
    return tuple(coeff)

class Sweep:
    def __init__(self,N):
        self.empty = Node(save=True)
        self.empty.through(N)
        self.one,self.two = {},{}
        for m in range(1,N-1):
            u = Node(self.empty,m,True)
            u.through(N-m)
            self.one[m] = u

    def weights(self,n):
        scale = n*(n-1)*lcm(*range(1,n+1))**2
        W,H = {},{}
        for b in range(2,n):
            for a in range(1,b):
                m,k = n-b,b-a
                if (m,k) not in self.two:
                    self.two[m,k] = Node(self.one[m],k)
                H[a,b] = tuple(self.two[m,k].through(a)[5:n-2])
                c = nested_profile(n,a,b)
                diag = c.pop((a,b))
                row = [v*scale for v in H[a,b]]
                for key,mult in c.items():
                    row = [v-mult*w for v,w in zip(row,W[key])]
                row = [divmod(v,diag) for v in row]
                assert all(rem==0 for _,rem in row)
                W[a,b] = tuple(v for v,_ in row)
        return scale,W,H

def primitive(p):
    g = gcd(*p)
    return tuple(v//g for v in p) if g else p

def ev(p,t):
    if t is None:
        return p[-1]
    if t==0:
        return p[0]
    a,b = t.numerator,t.denominator
    v,power = p[-1],1
    for c in p[-2::-1]:
        power *= b
        v = c*power-a*v
    return v

def rough(p):
    mx = max(map(abs,p))
    rr = np.roots([float(v/mx) for v in reversed(p)])
    if len(rr)!=len(p)-1 or any(v.real>=0 or abs(v.imag)>1.e-6*abs(v.real) for v in rr):
        return None
    return sorted(-v.real for v in rr)

def between(a,b):
    mid = sqrt(a*b)
    unit = Q(2)**(floor(log2(mid))-3)
    v = round(mid/float(unit))*unit
    return v if a<float(v)<b else Q(float(mid))

def certify(polys):
    ps = list(dict.fromkeys(primitive(p) for p in polys if any(p)))
    if not ps or any(p[0]<=0 or p[-1]<=0 for p in ps):
        return None,"endpoint"
    root = rough(ps[0])
    if root is None:
        return None,"proposal"
    lo,hi = root[:-1],root[1:]
    def propose():
        return tuple(between(a,b) for a,b in zip(lo,hi))
    sep = propose()
    def passes(p):
        return all((-1)**i*ev(p,t)>0 for i,t in enumerate(sep,1))
    for p in ps:
        if not passes(p):
            root = rough(p)
            if root is None:
                return None,"proposal"
            lo = list(map(max,lo,root[:-1]))
            hi = list(map(min,hi,root[1:]))
            if any(a>=b for a,b in zip(lo,hi)):
                return None,"gaps"
            sep = propose()
    if not all(passes(p) for p in ps):
        rr = [rough(p) for p in ps]
        if any(v is None for v in rr):
            return None,"proposal"
        lo = list(map(max,zip(*(v[:-1] for v in rr))))
        hi = list(map(min,zip(*(v[1:] for v in rr))))
        if any(a>=b for a,b in zip(lo,hi)):
            return None,"gaps"
        sep = propose()
        if not all(passes(p) for p in ps):
            return None,"uncertified"
    return sep,"certified"

def profile(s,lines):
    c,used = Counter(),set()
    for line in lines:
        edges = set(combinations(sorted(line),2))
        assert not used.intersection(edges) and len(line)<len(s)
        used.update(edges)
        b = sum(s[i] for i in line)
        for i in line:
            c[s[i],b] += 1
    for i,j in combinations(range(len(s)),2):
        if (i,j) not in used:
            b = s[i]+s[j]
            c[s[i],b] += 1
            c[s[j],b] += 1
    return c

def samples(n,count=140):
    rng = random.Random(437119+n)
    for it in range(count):
        k = rng.randint(3,n)
        if it%5==0:
            s = [1]*k
            for _ in range(n-k):
                s[rng.randrange(min(3,k))] += 1
        else:
            cut = [0]+sorted(rng.sample(range(1,n),k-1))+[n]
            s = [b-a for a,b in zip(cut,cut[1:])]
        ids = sorted(range(k),key=lambda i:-s[i])
        if it%4:
            h = rng.randrange(2,k)
            if it%4==1:
                line = ids[:h]
            elif it%4==2:
                line = ids[-h:]
            else:
                line = [ids[0]]+list(rng.sample(ids[1:],h-1))
            lines = [tuple(sorted(line))]
            pivot = max(line,key=lambda i:s[i])
            outside = sorted(set(ids)-set(line))
            rng.shuffle(outside)
            while len(outside)>=2:
                q = rng.randint(2,len(outside))
                center = pivot if it%3 else rng.choice(line)
                lines.append(tuple(sorted([center]+outside[:q])))
                del outside[:q]
        else:
            lines,used = [],set()
            for _ in range(k):
                if k<4: break
                line = tuple(sorted(rng.sample(ids,rng.randint(3,min(k-1,6)))))
                edges = set(combinations(line,2))
                if not edges.intersection(used):
                    used.update(edges)
                    lines.append(line)
        yield s,lines,profile(s,lines)

def concrete(W,c,i,D):
    v,rem = divmod(sum(W[key][i]*m for key,m in c.items()),D)
    assert rem==0
    return unpack(v,(i+4)//2)

def pencil_obstruction(n,P,sep):
    # At a point of multiplicity a, the line increments partition n-a
    # into at least two parts. Minimize each signed evaluation over ALL
    # such partitions, not just partitions seen in the sample.
    for i,t in enumerate((Q(0),)+tuple(sep)+(None,)):
        sg = 1 if t is None else (-1)**i
        V = {k:sg*ev(p,t) for k,p in P.items()}
        for a in range(1,n-1):
            h = n-a
            vals = [0]+[V[a,a+j] for j in range(1,h)]
            if min(vals[1:])>0:
                continue
            dp,parent = [0],[0]
            for u in range(1,h+1):
                val,j = min((dp[u-j]+vals[j],j) for j in range(1,min(u,h-1)+1))
                dp.append(val)
                parent.append(j)
            if dp[h]<=0:
                parts,u = [],h
                while u:
                    j = parent[u]
                    parts.append(j)
                    u -= j
                p = tuple(sum(P[a,a+j][k] for j in parts) for k in range(len(next(iter(P.values())))))
                return (a,tuple(parts),t,p)
    return None

start=time.monotonic()
sweep=Sweep(40)
totals=Counter()
tests=0
for n in range(8,41):
    D,W,H=sweep.weights(n)
    choices=list(samples(n))
    tally=Counter()
    residual=[]
    for r in range(5,n-2):
        i,d=r-5,(r-1)//2
        P={k:unpack(row[i],d) for k,row in W.items()}
        sep,why=certify(P.values())
        if sep is not None:
            tally["raw"]+=1
            continue
        tests+=len(choices)
        ps=[concrete(W,c,i,D) for sizes,lines,c in choices]
        ps.extend(unpack(row[i],d) for row in H.values())
        sep,why2=certify(ps)
        if sep is None:
            tally["sample-gap"]+=1
            residual.append((r,why,why2))
            for (sizes,lines,c),p in zip(choices,ps):
                if certify([p])[0] is None:
                    print("SAMPLE TO REBUILD",n,r,sizes,lines,p,flush=True)
                    break
            continue
        constraints=[ps[0]]
        for attempt in range(18):
            ob=pencil_obstruction(n,P,sep)
            if ob is None:
                tally["pencils"]+=1
                break
            a,parts,t,p=ob
            constraints.append(p)
            sep,why2=certify(constraints)
            if sep is None:
                break
        if ob is not None:
            tally["sample-only"]+=1
            residual.append((r,why,why2,a,parts,str(t)))
        elif n in (8,20,40) and r==n-3:
            print("full-rank pencil separators",n,r,tuple(map(str,sep)),flush=True)
    totals.update(tally)
    print(n,dict(tally),"unresolved",residual,"seconds",round(time.monotonic()-start,1),flush=True)
print("totals",dict(totals),"explicit geometry/rank tests",tests,flush=True)
```

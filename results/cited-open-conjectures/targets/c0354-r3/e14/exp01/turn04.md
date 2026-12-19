```python
from math import comb
from functools import cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

start = monotonic()
lastq = [28,32,35,38,40,34,30,29,30,26,23,24,24,19,19,19,19,19]
closed = {
    2: {2,8,*range(20,29)}, 3: {13}, 4: {4,9}, 5: {12},
    6: {6,*range(25,32)}, 7: set(range(27,35)), 8: {14,30},
    12: {16}, 13: {17,18}, 14: {18,19}, 15: {19}
}
todo = [(p,q) for p,r in enumerate(lastq,2) for q in range(p,r+1)
        if q not in closed.get(p,())]
assert len(todo)==278

@cache
def S(d,r):
    return sum(comb(d,j) for j in range(r+1))

def benchmark(p,q):
    z = [S(p+2*i,i)*S(q+14-2*i,7-i) for i in range(8)]
    return max(z), max(v-comb(p,i)*comb(q,7-i) for i,v in enumerate(z))

sl = [(a,j-a) for j in range(7) for a in range(j+1)]
U = np.array([[(u & ((1<<h)-1)).bit_count() for h in range(15)]
              for u in range(1<<14)], dtype=np.int16)
K = U[:,-1]
peak = (2*U-np.arange(15)).max(axis=1)
legal = [np.flatnonzero((peak>=2*a)&(peak>=2*K+2*b-14)).tolist() for a,b in sl]
piv = [[(h,h-int(U[u,h]),int(K[u]-U[u,h])) for h in range(15)
        if (h==0 or (u>>(h-1))&1) and (h==14 or not ((u>>h)&1))]
       for u in range(1<<14)]
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def oracle(vertices):
    us = np.fromiter((u for g,u in vertices),dtype=np.int32,count=len(vertices))
    aa,bb = np.array([sl[g] for g,u in vertices],dtype=np.int16).T
    V = U[us]
    pre, suf = [], []
    for h in range(15):
        l = V[:,h]-aa
        r = 14-h-V[:,-1]+V[:,h]-bb
        pre.append([bits(l>=z) for z in range(21)])
        suf.append([bits(r>=z) for z in range(21)])
    def compat(g,u):
        a,b = sl[g]
        left = right = 0
        for h,l,r in piv[u]:
            left |= pre[h][l+a]
            right |= suf[h][r+b]
        return left & right
    return compat

def quotient(p0,q0):
    raw = [(g,u) for g,(a,b) in enumerate(sl) if a<=p0 and b<=q0 for u in legal[g]]
    oracle0 = oracle(raw)
    byhash = defaultdict(list)
    reps, mult, deg = [], [], []
    for i,(g,u) in enumerate(raw):
        row = oracle0(g,u)
        assert (row>>i)&1
        bucket = byhash[hash(row)]
        for t in bucket:
            if oracle0(*reps[t])==row:
                mult[t][g] = mult[t].get(g,0)+1
                break
        else:
            bucket.append(len(reps))
            reps.append((g,u)); mult.append({g:1})
            deg.append(len(raw)-row.bit_count())
    assert sum(sum(m.values()) for m in mult)==len(raw)
    return reps,[tuple(m.items()) for m in mult],deg

def monomials(p,q):
    return [comb(p,a)*comb(q,b) for a,b in sl]

def classweights(mult,p,q):
    w = monomials(p,q)
    return [sum(c*w[g] for g,c in m) for m in mult]

def ordered_graph(reps,mult,deg,seed,mode):
    w = classweights(mult,*seed)
    if mode==0:
        order=sorted(range(len(w)),key=lambda i:(deg[i],-w[i],reps[i]))
    else:
        order=sorted(range(len(w)),key=lambda i:(-w[i],deg[i],reps[i]))
    full=(1<<len(w))-1
    rr=[reps[i] for i in order]
    oc=oracle(rr)
    adj=[full ^ oc(*v) for v in rr]
    return full,adj,[mult[i] for i in order]

def cover(full,adj,rem):
    # Every subtraction charges a pairwise-conflicting clique. One member
    # at most can be selected; the total charge is an integer upper bound.
    active=full
    cost=0
    for i,neighbors in enumerate(adj):
        while rem[i]:
            av=active & neighbors
            if not av:
                cost+=rem[i]
                rem[i]=0
                active ^= 1<<i
                break
            clique=[i]
            charge=rem[i]
            while av:
                b=av & -av
                k=b.bit_length()-1
                clique.append(k)
                if rem[k]<charge:
                    charge=rem[k]
                av &= adj[k]
            assert charge>0
            cost+=charge
            for k in clique:
                rem[k]-=charge
                if not rem[k]:
                    active ^= 1<<k
    assert not active
    return cost

groups=defaultdict(list)
for p,q in todo:
    groups[min(p,6),min(q,6)].append((p,q))
best={}
def run_group(key,pp):
    reps,mult,deg=quotient(*key)
    for mode in range(2):
        test=[z for z in pp if z not in best or best[z]>benchmark(*z)[0]]
        if not test or monotonic()-start>267:
            break
        seed=test[len(test)//2]
        full,adj,mm=ordered_graph(reps,mult,deg,seed,mode)
        for p,q in test:
            if monotonic()-start>270:
                break
            P,L=benchmark(p,q)
            rem=classweights(mm,p,q)
            assert all(rem)
            ub=cover(full,adj,rem)
            assert ub>=L
            best[p,q]=min(ub,best.get((p,q),ub))
        del adj
    print("support",key,"classes",len(reps),"pairs",len(pp),
          "closed",sum(z in best and best[z]<=benchmark(*z)[0] for z in pp),
          "elapsed",round(monotonic()-start,1),flush=True)

for key,pp in sorted(groups.items()):
    if monotonic()-start>267:
        break
    run_group(key,pp)

live=[(p,q) for p,q in todo if (p,q) not in best or best[p,q]>benchmark(p,q)[0]]
exact=[z for z in best if best[z]==benchmark(*z)[1]]
print("directly tested",len(best),"closed",len(todo)-len(live),
      "exact maxima matching split minus pin",len(exact))
print("still open by p:",{p:[q for a,q in live if a==p] for p in sorted({p for p,q in live})})
print("open tested (p,q,upper minus P):",
      [(p,q,best[p,q]-benchmark(p,q)[0]) for p,q in live if (p,q) in best][:100])
print("exact near ties (p,q,maximum,P):",
      [(p,q,best[p,q],benchmark(p,q)[0]) for p,q in sorted(exact)
       if benchmark(p,q)[0]-best[p,q]<=10])
```

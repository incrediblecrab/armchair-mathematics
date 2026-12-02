```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache
import numpy as np

rng = np.random.default_rng(470702)
B = 768
row = np.arange(B)[:, None]

def exact_counts(word, blue, a):
    w = tuple(map(int, word))
    n = len(w)
    @lru_cache(None)
    def extend(lo, hi, last, take_left, need):
        if not need:
            return 1
        if hi-lo < need:
            return 0
        if take_left:
            return sum(extend(j+1, hi, j, False, need-1)
                       for j in range(lo, hi-need+1) if not blue[w[last],w[j]])
        return sum(extend(lo, j, j, True, need-1)
                   for j in range(lo+need-1, hi) if not blue[w[last],w[j]])
    return (sum(extend(i+1,n,i,False,a-1) for i in range(n)),
            sum(extend(0,i,i,True,a-1) for i in range(n)))

def search(q, differences, total_options, a, seconds):
    blue = np.isin((np.arange(q)[:,None]-np.arange(q)) % q, differences)
    tris = sum(all(blue[i,j] for i,j in it.combinations(s,2))
               for s in it.combinations(range(q),3))
    assert tris == 0
    opts = np.array(total_options, dtype=np.int16)
    n = int(opts[0].sum())
    assert np.all(opts.sum(axis=1) == n) and n == 5*(a-1)//2
    red = ~blue
    k = 2*q
    pos = np.arange(k)[None,:]
    I = np.arange(B)
    pow8 = 8.0**np.arange(n+1)

    def evaluate(order, cuts, totals):
        labels = order % q
        mass = np.concatenate((cuts, totals-cuts), axis=1)[row, order]
        word = np.repeat(labels.ravel(), mass.ravel()).reshape(B,n)
        L = np.ones_like(word, dtype=np.uint8)
        R = L.copy()
        d = L[:,-1].copy()
        r = R[:,0].copy()
        potential = np.full(B, 16., dtype=float)
        for g in range(1,n):
            e = red[word[:,:-g],word[:,g:]]
            x,y = L[:,:-1],R[:,1:]
            L,R = np.maximum(x,e*(1+y)),np.maximum(y,e*(1+x))
            ld,rr = L[:,-1],R[:,0]
            np.maximum(d,ld,out=d)
            np.maximum(r,rr,out=r)
            potential += pow8[ld] + pow8[rr]
        return word,d,r,np.log(potential)/np.log(8)

    def record(w,d,r,E):
        nonlocal best
        m = np.maximum(d,r)
        j = int(np.lexsort((E,m))[0])
        key = (int(m[j]),float(E[j]))
        if best is None or key < best[0]:
            best = (key,int(d[j]),int(r[j]),w[j].tolist())
        if key[0] < a:
            counts = exact_counts(w[j],blue,a)
            assert counts == (0,0)
            print("COUNTEREXAMPLE q,N,a,b,blue differences,word,direct/reflected counts,blue triangles:",
                  q,n,a,3,differences,w[j].tolist(),counts,tris,flush=True)
            raise SystemExit

    start = time.monotonic()
    best = None
    tested = 0
    epochs = 0
    finished_chains = Counter()
    while epochs == 0 or time.monotonic()-start < seconds:
        totals = opts[(I + epochs*B) % len(opts)]
        cuts = rng.integers(0,totals+1)
        if epochs % 3 == 0:
            cuts[:] = totals
        order = np.argsort(rng.random((B,k)),axis=1)
        w,d,r,E = evaluate(order,cuts,totals)
        record(w,d,r,E)
        chainbest = np.maximum(d,r)
        tested += B
        for step in range(128):
            u,v = rng.integers(0,k,(2,B,1))
            lo,hi = np.minimum(u,v),np.maximum(u,v)
            move = rng.integers(0,5,(B,1))
            rev = np.where((lo<=pos)&(pos<=hi),lo+hi-pos,pos)
            ins = np.where(pos==v,u,np.where((u<=pos)&(pos<v),pos+1,
                           np.where((v<pos)&(pos<=u),pos-1,pos)))
            swp = np.where(pos==u,v,np.where(pos==v,u,pos))
            perm = np.where(move==0,rev,np.where(move==1,ins,
                            np.where(move==2,swp,pos)))
            new_order = order[row,perm]
            new_cuts = cuts.copy()
            z = rng.integers(0,q,B)
            change = move[:,0]>=3
            new_cuts[I[change],z[change]] = rng.integers(0,totals[I[change],z[change]]+1)
            w,nd,nr,NE = evaluate(new_order,new_cuts,totals)
            tested += B
            record(w,nd,nr,NE)
            chainbest = np.minimum(chainbest,np.maximum(nd,nr))
            T = 0.7*(0.035/0.7)**(step/127)
            accept = (NE-E <= -T*np.log(np.maximum(rng.random(B),1e-300)))
            order[accept],cuts[accept],E[accept] = new_order[accept],new_cuts[accept],NE[accept]
            if time.monotonic()-start >= seconds:
                break
        finished_chains.update(map(int,chainbest))
        epochs += 1
    key,d,r,w = best
    counts = exact_counts(w,blue,a)
    assert (counts[0]>0) == (d>=a) and (counts[1]>0) == (r>=a)
    print("q,N,a =", (q,n,a), "triangle count =",tris,
          "evaluations (including repeats) =",tested,
          "chain minima =",sorted(finished_chains.items()),
          "best max/d/r =", (key[0],d,r), "word =", w,
          "exact target embeddings (direct,reflected) =",counts,flush=True)

search(8,[1,4,7],[[2,3]*4],9,62)
search(8,[1,4,7],[[4]*8],14,62)

q = 13
diff = [1,5,8,12]
sets = {tuple(s) for s in it.combinations(range(q),7)}
orbits = []
while sets:
    s = min(sets)
    orbit = {tuple(sorted((h*x+t)%q for x in s))
             for h in diff for t in range(q)}
    assert orbit <= sets
    sets -= orbit
    orbits.append(s)
ind4 = [s for s in it.combinations(range(q),4)
        if all((x-y)%q not in diff for x,y in it.combinations(s,2))]
assert not any(all((x-y)%q not in diff for x,y in it.combinations(s,2))
               for s in it.combinations(range(q),5))
def clique(s):
    return max(4+len(set(s).intersection(v)) for v in ind4)
print("13-label doubled-set affine orbit representatives by weighted clique:",
      sorted(Counter(map(clique,orbits)).items()),flush=True)
options = [[1+int(i in s) for i in range(q)] for s in orbits]
search(13,diff,options,9,92)
```

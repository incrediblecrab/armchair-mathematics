```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
import numpy as np

def rot(x, j, q):
    return ((x << j) | (x >> (q-j))) & ((1 << q)-1)

def or_table(bits):
    a = [0]
    for b in bits:
        a += [v | b for v in a]
    return a

def transition_engine(q):
    p = 1 << q
    a = np.array([or_table([rot(x,j,q) for j in range(q)]) for x in range(p)],
                 dtype=np.uint8)
    pc = np.array([i.bit_count() for i in range(p)], dtype=np.uint8)
    def cost(prev, cur):
        return pc[a[:,prev][:,None,:] | a[:,cur][None,:,:]].reshape(p*p,-1)
    return a, pc, cost

def union_sizes(cost, edges):
    u = cost[edges[:,0]].astype(np.int16)
    for j in range(1, edges.shape[1]):
        u += cost[edges[:,j]]
    return u

# A balanced transition multigraph splits into simple directed cycles.
# For any fixed increasing witness rule U, a global accepted profile is
# an intersection of component profiles, so EACH component is accepted.
# Thus count(global,U) <= product count(cycle,U), while the benchmark
# factors exactly. This also applies before maximizing U over middle pairs.
def cycles(q, defect, budget):
    p = 1 << q
    words = defaultdict(list)
    for k in range(budget+1):
        for partial in combinations(range(1,p-1),k):
            if sum(defect[x] for x in partial) > budget:
                continue
            for extra in ((),(0,),(p-1,),(0,p-1)):
                v = sorted(partial + extra)
                if v:
                    for tail in permutations(v[1:]):
                        words[len(v)].append((v[0],)+tail)
    result = {}
    for h, ws in sorted(words.items()):
        w = np.array(ws, dtype=np.int16)
        e = np.roll(w,1,axis=1).astype(np.int32)*p + w
        result[h] = w, e
    return result

def direct(w,q,shifts):
    h = len(w)
    blocks = [sum(rot(int(w[(j-y)%h]),x,q) << (j*q) for j in range(h))
              for x,y in shifts]
    return [v.bit_count() for v in or_table(blocks)]

def fano():
    q = 7
    a,pc,cost = transition_engine(q)
    lines = [rot(sum(1<<((-j)%7) for j in (0,1,3)),i,7) for i in range(7)]
    assert all(x & y for x in lines for y in lines)
    # Each line contains two shifts at the same lift; in every partial
    # column their union costs at least one extra point. Three partial
    # columns already bound the seven upsets by 7/8 of the benchmark.
    defect = [int(0<x<127) for x in range(128)]
    for s in range(128):
        if s.bit_count()==2:
            assert np.all(pc[a[:,s]].astype(int) >= pc.astype(int)+defect)
    data = cycles(q,defect,2)
    coeff = Counter()
    for r,s in enumerate(or_table(lines)[1:],1):
        coeff[s] += 1 if r.bit_count()%2 else -1
    masks = np.array(lines+sorted(set(coeff)-set(lines)))
    co = np.array([coeff[int(s)] for s in masks],dtype=np.int64)
    stats = defaultdict(Counter)
    examples = {}
    for lift in range(128):
        c = cost(masks & lift,masks & (127^lift))
        for h,(ws,es) in data.items():
            n = 7*h
            pw = 1 << np.arange(n+1,dtype=np.int64)
            for i in range(0,len(ws),2048):
                w,e = ws[i:i+2048],es[i:i+2048]
                b = pc[w].sum(axis=1).astype(int)
                bench = pw[n-b]
                u = union_sizes(c[:,:7],e)
                bound = pw[n-u].sum(axis=1)
                ix = np.flatnonzero(bound > bench)
                # If bound == bench, the upsets overlap at the full set,
                # so this rejection is a strict loss as well.
                st = stats[h]
                st["tested"] += len(w)
                st["sieve_loss"] += len(w)-len(ix)
                if not len(ix):
                    continue
                full = union_sizes(c,e[ix])
                scores = pw[n-full] @ co
                assert np.all(scores>0)
                eq = scores==bench[ix]
                st["IE_loss"] += int((scores<bench[ix]).sum())
                st["constant_tie" if lift in (0,127) else "mixed_tie"] += int(eq.sum())
                for j in np.flatnonzero(scores>bench[ix]):
                    t = ix[j]
                    shifts = [(x,(lift>>x)&1) for x in range(7)]
                    d = direct(w[t],7,shifts)
                    val = sum((-1 if r.bit_count()%2==0 else 1)*(1<<(n-d[s]))
                              for r,s in enumerate(or_table(lines)[1:],1))
                    assert val==scores[j] and np.array_equal(full[j],np.array(d)[masks])
                    print("FANO WIN",h,w[t].tolist(),shifts,lines,val,int(bench[t]),flush=True)
                    return True
                if lift not in (0,127):
                    for j in np.flatnonzero(eq):
                        t = ix[j]
                        if np.count_nonzero((w[t]!=0)&(w[t]!=127))==2:
                            examples.setdefault(h,(w[t].tolist(),lift,int(scores[j])))
                            break
    for h in sorted(data):
        print("Fano h, simple cycles, results:",h,len(data[h][0]),dict(stats[h]))
    print("Fano mixed two-partial tie examples (columns, lift mask, count)",examples,flush=True)
    return False

def ten():
    q = 5
    a,pc,cost = transition_engine(q)
    # Every profile of size >=5 contains a monochromatic triple from one
    # of the two layers. There are 20 such triples. Each costs at least
    # defect[x] extra points in column x relative to its layer's B.
    defect = [min(2,5-x.bit_count()) if x else 0 for x in range(32)]
    for s in range(32):
        if s.bit_count()==3:
            assert np.all(pc[a[:,s]].astype(int) >= pc.astype(int)+defect)
    # At total defect >=5, the count is <=20/32 times the benchmark.
    data = cycles(q,defect,4)
    masks = np.arange(1024)
    c = cost(masks>>5,masks&31)
    pop = np.array([int(s).bit_count() for s in masks])
    half = masks[(pop==5)&(masks<(1023^masks))]
    tail = np.array([(-1)**(int(r)-6)*comb(int(r)-1,5) if r>=6 else 0 for r in pop],
                    dtype=np.int64)
    for h,(ws,es) in data.items():
        n = h*5
        pw = 1 << np.arange(n+1,dtype=np.int64)
        st = Counter()
        best,example = Fraction(-1),None
        for i in range(0,len(ws),128):
            w,e = ws[i:i+128],es[i:i+128]
            u = union_sizes(c,e)
            z = pw[n-u]
            weights = z.copy()
            for j in range(10):
                v = weights.reshape(len(e),-1,2,1<<j)
                v[:,:,0,:] -= v[:,:,1,:]
            assert weights.min()>=0 and np.all(weights.sum(axis=1)==1<<n)
            above = z @ tail
            assert np.array_equal(above,weights[:,pop>5].sum(axis=1))
            middle = np.maximum(weights[:,half],weights[:,1023^half]).sum(axis=1)
            score = above+middle
            bench = z[:,1]
            assert np.array_equal(bench,pw[n-pc[w].sum(axis=1).astype(int)])
            ties = score==bench
            for k in np.flatnonzero(ties):
                st["ties_"+str(np.count_nonzero((w[k]!=0)&(w[k]!=31)))+"_partial"] += 1
            below = np.flatnonzero(score<bench)
            st["strict_loss"] += len(below)
            if len(below):
                k = below[np.argmax(np.left_shift(score[below],u[below,1]))]
                r = Fraction(int(score[k]),int(bench[k]))
                if r>best:
                    best,example = r,(w[k].tolist(),int(above[k]),int(middle[k]),int(bench[k]))
            for k in np.flatnonzero(score>bench):
                assert np.array_equal(direct(w[k],5,[(x%5,x//5) for x in range(10)]),u[k])
                print("TEN WIN component",h,w[k].tolist(),int(above[k]),int(middle[k]),
                      int(score[k]),int(bench[k]),"chosen middle",
                      np.where(weights[k,half]>=weights[k,1023^half],half,1023^half).tolist(),
                      flush=True)
                return True
        print("Ten length, simple cycles, results:",h,len(ws),dict(st),
              "best strict ratio",str(best),"example (columns,above,middle,benchmark)",example,
              flush=True)
    return False

if not fano():
    ten()
```

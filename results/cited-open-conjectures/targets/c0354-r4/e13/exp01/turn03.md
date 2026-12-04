```python
from math import comb
from hashlib import sha256
from time import monotonic
import numpy as np

def K(d,t):
    h,f = divmod(d-t,2)
    return 2**f * sum(comb(d-f,j) for j in range(h+1))

# Replay the zero-margin branch, and check the two mixed lower-degree
# budgets without using any previously reported lower-slack optimality.
def certify(p,q,s,cap):
    start = monotonic()
    n = p+q+s
    us = np.arange(2**s)
    pc = np.array([int(u).bit_count() for u in us], dtype=np.int16)
    H = np.zeros((len(us),len(us)),dtype=np.int16)
    for k in range(1,s+1):
        a = pc[us >> (s-k)]
        np.maximum(H,a[:,None]+a-k,out=H)
    Z = H+s-pc[:,None]-pc
    layers = [(u,a,b) for u in range(len(us)) for a in range(cap+1)
              for b in range(cap+1-a) if 2*a<=H[u,u] and 2*b<=Z[u,u]]
    U,A,B = np.asarray(layers,dtype=np.int16).T
    groups, members, reps = {}, [], []
    for k,(u,a,b) in enumerate(layers):
        bad = ((H[u,U]<a+A) | (Z[u,U]<b+B) |
               ((U==u) & (np.maximum(A,a)+np.maximum(B,b)>cap)))
        assert not bad[k]
        key = np.packbits(bad,bitorder="little").tobytes()
        if key not in groups:
            groups[key] = len(reps)
            reps.append(k)
            members.append([])
        members[groups[key]].append(k)
    conf = np.stack([np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                     bitorder="little")[reps] for key in groups]).astype(bool)
    assert np.array_equal(conf,conf.T) and not conf.diagonal().any()
    deg = list(map(int,conf.sum(axis=1)))
    R = len(deg)
    w0 = [sum(comb(p,layers[k][1])*comb(q,layers[k][2]) for k in ks)
          for ks in members]
    order = sorted(range(R),key=lambda x:(-w0[x],deg[x],x))
    inv = {x:i for i,x in enumerate(order)}
    w = [w0[x] for x in order]
    bits = [1<<i for i in range(R)]
    root = (1<<sum(v>0 for v in w))-1
    seeds = [inv[x] for x in sorted(range(R),key=lambda x:(deg[x],x)) if w0[x]]
    top = sum(bits[inv[x]] for x,ks in enumerate(members) if any(
              a+b==cap and a<=p and b<=q for _,a,b in (layers[k] for k in ks)))
    nb = [int.from_bytes(row,'little') for row in
          np.packbits(conf[np.ix_(order,order)],axis=1,bitorder="little")]
    splits = [K(p+d,p)*K(q+s-d,q) for d in range(s+1)]
    M = max(splits)
    transcript = sha256()
    nodes,leaves = [],[]

    def price(S):
        live = S
        received = [0]*R
        total = 0
        for u in seeds:
            while live & bits[u]:
                vs = [u]
                cand = live & nb[u]
                while cand:
                    v = (cand & -cand).bit_length()-1
                    vs.append(v)
                    cand &= nb[v]
                amt = min(w[v]-received[v] for v in vs)
                assert amt>0
                C = sum(bits[v] for v in vs)
                for v in vs:
                    assert (C ^ bits[v]) & ~nb[v] == 0
                    received[v] += amt
                    if received[v]==w[v]:
                        live ^= bits[v]
                total += amt
                transcript.update(f"{amt}:{','.join(str(order[v]) for v in vs)}\n".encode())
        assert not live
        assert all(got==(w[v] if S & bits[v] else 0) for v,got in enumerate(received))
        return total

    def visit(S,fixed,path):
        bound = fixed+price(S)
        if bound<=M:
            leaves.append((path,fixed,bound))
            return bound
        assert S, ("strict feasible witness",path,fixed,M)
        T = S & top
        bit = T & -T if T else S & -S
        v = bit.bit_length()-1
        nodes.append((path,bound,order[v],w[v],[layers[k] for k in members[order[v]]][:8]))
        assert monotonic()-start<180
        rest = S ^ bit
        return min(bound,max(visit(rest & ~nb[v],fixed+w[v],path+"+"),
                             visit(rest,fixed,path+"-")))

    ub = visit(root,0,"")
    print("p,q,s,cap,classes,upper,M:",p,q,s,cap,R,ub,M,
          "branch nodes:",len(nodes),"leaves:",len(leaves))
    print("first splits:",nodes[:4],"first leaves (path,fixed,upper):",leaves[:6])
    print("verified clique-price transcript:",transcript.hexdigest(),flush=True)
    return splits

splits = certify(2,2,10,4)
print("all eleven product sizes at (2,2):",splits)
for p,q,s in [(3,3,6),(5,3,4)]:
    certify(p,q,s,s//2)

# Direct certificate for the tight survivor: use |X|=6 and |Y|=8.
F = [x for x in range(1<<14) if (x & 63).bit_count()>=4 and (x>>6).bit_count()<=3]
minones = min((x & y).bit_count() for i,x in enumerate(F) for y in F[:i+1])
minzeros = min(14-(x | y).bit_count() for i,x in enumerate(F) for y in F[:i+1])
assert len(F)==max(splits) and minones==minzeros==2
print("explicit tie: size, unordered pairs including self, minimum intersection, minimum common omissions:",
      len(F),len(F)*(len(F)+1)//2,minones,minzeros)
```

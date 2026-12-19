```python
from math import comb
from time import monotonic
from random import Random
from itertools import combinations
import numpy as np

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def members(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def K(m,t):
    e = (m-t)%2
    return (1<<e)*sum(comb(m-e,j) for j in range((m-e-t)//2+1))

def prepare(s,pmax,qmax):
    Z = 1<<s
    zrange = np.arange(Z)
    J = np.arange(s+1,dtype=np.int16)
    T = np.zeros((Z,s+1),np.int16)
    for j in range(s):
        T[:,j+1] = T[:,j]+((zrange>>j)&1)
    H = (2*T-J).max(axis=1)
    L = H+s-2*T[:,-1]
    chunks = [(zrange[(H>=2*u)&(L>=2*v)],u,v)
              for u in range(min(s//2,pmax)+1)
              for v in range(min(s//2-u,qmax)+1)]
    zs = np.concatenate([a for a,u,v in chunks])
    us = np.concatenate([np.full(len(a),u,np.int16) for a,u,v in chunks])
    vs = np.concatenate([np.full(len(a),v,np.int16) for a,u,v in chunks])
    paths = (T[zs]-us[:,None],J-T[zs,-1,None]+T[zs,::-1]-vs[:,None])

    def build(A,B,collect):
        # A negative count at cut j cannot witness a pair, since every
        # partner has count at most j. Clamping at -1 preserves all edges.
        paths = (np.maximum(A,-1),np.maximum(B,-1))
        le,ge = [],[]
        for path in paths:
            le.append([[bits(c<=h) for h in range(-1,j+1)] for j,c in enumerate(path.T)])
            ge.append([[bits(c>=h) for h in range(j+2)] for j,c in enumerate(path.T)])
        N = len(A)
        full = (1<<N)-1
        groups,edges,down = {},[],[]
        for i,(f,g) in enumerate(zip(paths[0].tolist(),paths[1].tolist())):
            red = blue = 0
            dom = full
            for j,(x,y) in enumerate(zip(f,g)):
                red |= ge[0][j][j-x]
                blue |= ge[1][j][j-y]
                if not collect:
                    dom &= le[0][j][x+1] & le[1][j][y+1]
            row = red & blue
            assert row & (1<<i)
            if collect:
                groups.setdefault(row,[]).append(i)
            else:
                edges.append(full^row)
                down.append(dom)
        return list(groups.values()) if collect else (edges,down)
    groups = build(*paths,True)
    reps = np.array([group[0] for group in groups])
    bad,down = build(paths[0][reps],paths[1][reps],False)
    print("slack",s,"type domain",pmax,qmax,"types/classes",len(zs),len(groups),flush=True)
    return groups,zs,us,vs,bad,down

def certify_hit(s,p,q,groups,zs,us,vs,S,products):
    import base64,zlib
    n = s+p+q
    F = []
    for c in members(S):
        for i in groups[c]:
            z,u,v = int(zs[i]),int(us[i]),int(vs[i])
            for omit in combinations(range(p),u):
                head = ((1<<p)-1)^sum(1<<j for j in omit)
                for tail in combinations(range(q),v):
                    F.append(head|(z<<p)|(sum(1<<j for j in tail)<<(p+s)))
    assert len(set(F))==len(F)>max(products)
    def factor(m,t):
        r = m-(m-t)%2
        return sum(2*(a&((1<<r)-1)).bit_count()>=r+t for a in range(1<<m))
    assert products==[factor(p+j,p)*factor(q+s-j,q) for j in range(s+1)]
    # For every B simultaneously compute min_{A in F} sum_i A_i B_i.
    def min_common(words):
        cost = np.full(1<<n,n+1,dtype=np.uint8)
        cost[words] = 0
        for j in range(n):
            pair = cost.reshape(-1,2,1<<j)
            x,y = pair[:,0,:].copy(),pair[:,1,:].copy()
            np.minimum(x,y,out=pair[:,0,:])
            np.minimum(x,y+1,out=pair[:,1,:])
        return int(cost[words].min())
    words = np.array(F)
    lo = min_common(words)
    hi = n-min_common(((1<<n)-1)^words)
    assert lo>=p and hi<=n-q
    data = b"".join(w.to_bytes((n+7)//8,"little") for w in sorted(F))
    print("HIT (n,p,q), size, min intersection, max union, split products:",
          (n,p,q),len(F),lo,hi,products)
    print("Sorted bitstrings, bit 0 = coordinate 1, each little-endian ceil(n/8) bytes; zlib+base64:",
          base64.b64encode(zlib.compress(data,9)).decode(),flush=True)

def solve(s,p,q,data,end):
    groups,zs,us,vs,bad,down = data
    C = len(groups)
    n = s+p+q
    split = [K(p+j,p)*K(q+s-j,q) for j in range(s+1)]
    P = max(split)
    coef = {(u,v):comb(p,u)*comb(q,v) for u in range(s//2+1) for v in range(s//2+1-u)}
    ws = [sum(coef[int(us[i]),int(vs[i])] for i in group) for group in groups]
    active = sum(1<<i for i,w in enumerate(ws) if w)
    planes = [(j,sum(1<<i for i,w in enumerate(ws) if (w>>j)&1))
              for j in range(max(ws).bit_length())]
    def weight(x):
        return sum((x&b).bit_count()<<j for j,b in planes)
    assert weight(active)==sum(comb(n,min(j,s-j)) for j in range(s+1))
    ids = list(members(active))
    rng = Random(20261202)
    rng.shuffle(ids)
    # Screen promising pivots first, but always scan all if necessary.
    ids.sort(key=lambda i:-min((active&bad[i]).bit_count(),(active&down[i]).bit_count()))
    fixed = ids[:100]+rng.sample(ids,min(180,len(ids)))
    bfixed = set(fixed)
    order = list(dict.fromkeys(fixed))+[i for i in ids if i not in bfixed]
    checks = nodes = forced = exact = 0
    stack = [active]
    while stack and monotonic()<end:
        S = stack.pop()
        nodes += 1
        need = weight(S)-P
        if need<=0:
            continue
        elim = seen = 0
        best,branch = (-1,-1),None
        for i in order:
            if not (S>>i)&1:
                continue
            x = S&bad[i]
            if not x:
                continue
            seen += 1
            y = S&down[i]
            wx,wy = weight(x),weight(y)
            # Every inclusion-maximal clique in S either omits all x
            # (contains i), or omits all y (does not contain i).
            if wx>=need:
                elim |= y
            if wy>=need:
                elim |= x
            score = min(wx,wy),max(wx,wy)
            if score>best:
                best,branch = score,(i,x,y)
            if (elim and seen>=36) or (seen>=140 and best[0]*12>=need) or seen>=350:
                break
        checks += seen
        if elim:
            forced += 1
            stack.append(S & ~elim)
            continue
        if branch is None:
            certify_hit(s,p,q,groups,zs,us,vs,S,split)
            return True
        i,x,y = branch
        # Strengthen only the chosen pivot: N_S[j] subset N_S[i] iff
        # every remaining nonneighbor of i is also a nonneighbor of j.
        rest = S & ~(x|y)
        if rest:
            exact += 1
            # Each witness h in x immediately forbids all j outside bad[h].
            sample = x
            for _ in range(12):
                h = sample & -sample
                if not h:
                    break
                sample ^= h
                rest &= bad[h.bit_length()-1]
            if rest:
                y |= sum(1<<j for j in members(rest) if not (x & ~bad[j]))
        if weight(y)>=need:
            forced += 1
            stack.append(S^x)
        else:
            stack.extend((S^y,S^x))
    print((n,p,q),"P",P,"optimal first blocks",[p+j for j,b in enumerate(split) if b==P],
          "nodes/forced/strengthened",nodes,forced,exact,"pending",len(stack),
          "EXCLUDED" if not stack else "UNKNOWN",flush=True)
    return False

end = monotonic()+272
for s,pmax,qmax,points in [
    (11,2,3,[(2,2,10),(2,3,10)]),
    (13,3,4,[(2,2,85),(2,3,48),(3,3,42),(2,4,20),(3,4,20)]),
    (12,3,4,[(2,2,18),(2,3,12),(3,3,12)])]:
    if monotonic()>=end:
        break
    data = prepare(s,pmax,qmax)
    hit = False
    for p,q,seconds in points:
        if monotonic()>=end:
            break
        hit = solve(s,p,q,data,min(end,monotonic()+seconds))
        if hit:
            break
    del data
    if hit:
        break
```

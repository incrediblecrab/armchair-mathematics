```python
from math import comb
from time import monotonic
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

def batch(s,points,end):
    Z = 1<<s
    z = np.arange(Z,dtype=np.int32)
    T = np.zeros((Z,s+1),np.int8)
    for j in range(s):
        T[:,j+1] = T[:,j]+((z>>j)&1)
    J = np.arange(s+1,dtype=np.int8)
    H = (2*T-J).max(axis=1)
    L = H+s-2*T[:,-1]
    chunks = [(z[(H>=2*u)&(L>=2*v)],u,v)
              for u in range(s//2+1) for v in range(s//2+1-u)]
    chunks = [(x,u,v) for x,u,v in chunks if len(x)]
    zs = np.concatenate([x for x,u,v in chunks])
    us = np.concatenate([np.full(len(x),u,np.int8) for x,u,v in chunks])
    vs = np.concatenate([np.full(len(x),v,np.int8) for x,u,v in chunks])
    N = len(zs)
    # Red paths count middle ones from the left, blue paths middle zeros from the right.
    paths = (T[zs]-us[:,None], J-T[zs,-1,None]+T[zs,::-1]-vs[:,None])
    allbits = (1<<N)-1
    bounds = []
    for A in paths:
        side = []
        for j,col in enumerate(A.T):
            low,high = int(col.min()),int(col.max())
            side.append((low,high,[bits(col<=h) for h in range(low,high)]))
        bounds.append(side)
    def rule(side,path):
        a,b = allbits,allbits
        for j,(h,(low,high,le)) in enumerate(zip(path,bounds[side])):
            h = int(h)
            k = j-1-h
            if min(h,k)<low:
                return None
            if h<high:
                a &= le[h-low]
            if k<high:
                b &= le[k-low]
            if not (a and b):
                return None
        assert not a&b
        return (a,b) if a<b else (b,a)

    # If two surviving paths lie below h(j) and j-1-h(j) respectively,
    # their prefix counts never sum to j. A clique must omit one entire side.
    # Start with inexpensive separators; generate missing separators on demand.
    ruleset = set()
    for t in range(3):
        for switches in combinations(range(1,s),t):
            for start in range(2):
                path = [0]
                bit = start
                for j in range(s):
                    if j in switches:
                        bit ^= 1
                    path.append(path[-1]+bit)
                for side in range(2):
                    for shift in (0,-1):
                        r = rule(side,[h+shift for h in path])
                        if r:
                            ruleset.add(r)
    rules = sorted(ruleset,key=lambda r:-min(r[0].bit_count(),r[1].bit_count()))
    print("slack",s,"types",N,"initial distinct separator rules",len(rules),flush=True)

    for p,q,budget in points:
        if monotonic()>=end:
            break
        deadline = min(end,monotonic()+budget)
        split = [K(p+j,p)*K(q+s-j,q) for j in range(s+1)]
        P = max(split)
        weights = [comb(p,u)*comb(q,v) for x,u,v in chunks]
        active = 0
        planes = [0]*max(weights).bit_length()
        off = 0
        for (x,u,v),w in zip(chunks,weights):
            group = ((1<<len(x))-1)<<off
            off += len(x)
            if w:
                active |= group
            for j in members(w):
                planes[j] |= group
        planes = [(j,b) for j,b in enumerate(planes) if b]
        def weight(a):
            return sum((a&b).bit_count()<<j for j,b in planes)
        n = s+p+q
        assert weight(active)==sum(comb(n,min(i,s-i)) for i in range(s+1))
        nodes = packing = forced = extra = 0
        stack = [active]
        while stack and monotonic()<deadline:
            S = stack.pop()
            nodes += 1
            need = weight(S)-P
            if need<=0:
                continue
            best,choice = (-1,-1),None
            pool = S
            packed = 0
            active_rules = 0
            # Disjoint complete bipartite conflict subgraphs give additive
            # lower bounds on the weight that must be removed from S.
            for a,b in rules:
                x,y = S&a,S&b
                if not x or not y:
                    continue
                wx,wy = weight(x),weight(y)
                if min(wx,wy)>=need:
                    packed = need
                    break
                if max(wx,wy)>=need:
                    stack.append(S^(x if wx<wy else y))
                    forced += 1
                    break
                if pool:
                    xx,yy = pool&x,pool&y
                    if xx and yy:
                        packed += min(weight(xx),weight(yy))
                        if packed>=need:
                            break
                        pool &= ~(xx|yy)
                score = min(wx,wy),max(wx,wy)
                if score>best:
                    best,choice = score,(x,y)
                active_rules += 1
                if active_rules>=64:
                    break
            if packed>=need:
                packing += 1
                continue
            if active_rules<64 and 'wx' in locals() and choice is not None:
                pass
            # Distinguish a forced branch from a scan that ended normally.
            if x and y and max(weight(x),weight(y))>=need:
                continue
            if choice is None:
                # A conflict with path f is exactly a path below j-1-f(j).
                # If no such pair exists in either orientation, S is a clique.
                added = False
                for i in members(S):
                    if monotonic()>=deadline:
                        stack.append(S)
                        break
                    for side,A in enumerate(paths):
                        r = rule(side,A[i])
                        if r and S&r[0] and S&r[1]:
                            assert r not in ruleset
                            ruleset.add(r)
                            rules.insert(0,r)
                            extra += 1
                            choice = (S&r[0],S&r[1])
                            added = True
                            break
                    if added:
                        break
                else:
                    print("CANDIDATE needing independent direct certificate",(n,p,q),
                          "weight",weight(S),"products",split,"types",
                          [(int(zs[i]),int(us[i]),int(vs[i])) for i in members(S)],flush=True)
                    return True
                if not added:
                    break
            stack.extend(S^b for b in choice)
        print((n,p,q),"P",P,"optimal first block sizes",
              [p+i for i,v in enumerate(split) if v==P],"nodes/packing/forced/new rules",
              (nodes,packing,forced,extra),"pending",len(stack),
              "EXCLUDED" if not stack else "UNKNOWN",flush=True)
    return False

end = monotonic()+265
for s,points in [
    (11,[(2,2,5)]),
    (13,[(2,2,16),(2,3,16),(3,3,16),(2,6,16),(3,7,16),(8,13,16),(24,24,16)]),
    (15,[(2,2,45),(2,3,35),(3,5,35),(2,8,25)])]:
    if monotonic()>=end or batch(s,points,end):
        break
```

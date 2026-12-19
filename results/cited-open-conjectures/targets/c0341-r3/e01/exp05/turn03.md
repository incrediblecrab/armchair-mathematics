```python
from itertools import product, permutations
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()
S = list(product((1,2,3), repeat=6))
V = np.array(S, dtype=np.int16)
P = 729
C = [i for i in range(32) if i.bit_count()==2]
D = np.array(C)
rel = np.where(D[:,None]==D, 2, np.where((D[:,None]&D)==0,0,1)).astype(np.int32)
allow = np.stack((rel==0, rel!=0, rel!=2))
J = [int(np.flatnonzero(rel[0]==r)[0]) for r in (2,1,0)]

def roots(j):
    fs = []
    for p in permutations(range(5)):
        f = [C.index(sum(1<<p[t] for t in range(5) if c>>t&1)) for c in C]
        if f[0]==0 and f[j]==j:
            fs.append(f)
    return [s for s in range(100) if all(s<=10*f[s//10]+f[s%10] for f in fs)]
reps = {j:roots(j) for j in J}

# Packed exact truth table for colorability with one three-sector period.
def pack(x):
    return np.packbits(x, axis=-1, bitorder='little')

def quotient():
    u,v,w,t = np.indices((10,)*4).reshape(4,-1)
    def code(j,x,y,u,v):
        h = rel[x,u]
        for r in (rel[y,v],rel[x,y],rel[y,u],rel[0,x],rel[j,y]):
            h = 3*h+r
        return h
    keys = []
    for j in J:
        middle = code(j,u,v,w,t)
        for s in reps[j]:
            x,y = divmod(s,10)
            first,last = code(j,x,y,u,v),code(j,w,t,x,y)
            keys.append(np.unique((last*P+first)*P+middle))
    keys = np.unique(np.concatenate(keys))
    Q = np.zeros((P*P,92), dtype=np.uint8)
    cuts = np.searchsorted(keys,np.arange(P+1)*P**2)
    for i,rs in enumerate(V-1):
        possible = np.ones(P,dtype=bool)
        for d,r in enumerate(rs):
            possible &= ((V[:,d]==1)&(r==0) | (V[:,d]==2)&(r!=0) |
                         (V[:,d]==3)&(r!=2))
        ids = keys[cuts[i]:cuts[i+1]] % P**2
        Q[ids] |= pack(possible)
    Q = Q.reshape((3,)*12+(92,))
    for k in range(12):
        h = np.moveaxis(Q,k,0)
        v3 = h[0] | h[1]
        h[1] |= h[2]
        h[2] = v3
    return Q.reshape(P,P,92)

def signatures(n):
    adj = [[] for _ in range(2*n+2)]
    for i in range(n):
        x,y,u,v = 2*i,2*i+1,2*((i+1)%n),2*((i+1)%n)+1
        for k,(s,t) in enumerate(((x,u),(y,v),(x,y),(y,u),(2*n,x),(2*n+1,y))):
            z = 6*(i%3)+k
            adj[s].append((t,z))
            adj[t].append((s,z))
    sig = set()
    for root in range(len(adj)):
        def visit(s,seen,path):
            for t,z in adj[s]:
                if t==root and len(path)>=2:
                    sig.add(tuple(sorted(path+(z,))))
                elif t>root and t not in seen and len(path)<4:
                    visit(t,seen|{t},path+(z,))
        visit(root,{root},())
    return sig

def eligibility(sig):
    G = np.full((P,P,92),255,dtype=np.uint8)
    G[:,:,-1] = 1
    for path in sig:
        d = []
        for i in range(3):
            ks = [k%6 for k in path if k//6==i]
            d.append(V[:,ks].sum(axis=1,dtype=np.int16) if ks else np.zeros(1,np.int16))
        ab = d[0][:,None]+d[1]
        if len(d[2])==1:
            G *= ((ab%2==0)|(ab>=7))[:,:,None]
        else:
            total = np.arange(16)[:,None]+d[2]
            masks = pack((total%2==0)|(total>=7))
            G &= masks[ab]
    return G

def unpack(x):
    return np.unpackbits(x,axis=-1,count=P,bitorder='little').view(np.bool_)

def analyze(G,Q,needminimal):
    eligible = failed = 0
    mins = []
    for a in range(P):
        g = unpack(G[a])
        r = G[a] & ~Q[a]
        # Lexicographically least cyclic rotation of a nonconstant triple.
        eligible += int(g[a:,a+1:].sum())
        failed += int(unpack(r)[a:,a+1:].sum())
        if not needminimal:
            continue
        for k,v in enumerate(S[a]):
            if v==3:
                r &= ~G[a-2*3**(5-k)]
        m = unpack(r).reshape((3,)*12)
        gg = g.reshape((3,)*12)
        for k in range(12):
            np.moveaxis(m,k,0)[2] &= ~np.moveaxis(gg,k,0)[0]
        b,c = np.nonzero(m.reshape(P,P)[a:,a+1:])
        if len(b):
            mins.append(((a*P+b+a)*P+c+a+1).astype(np.int32))
    return eligible, failed, np.concatenate(mins) if mins else np.zeros(0,np.int32)

Q = quotient()
s3,s6,s9 = (signatures(n) for n in (3,6,9))
assert s6==s9
for n,sig in ((3,s3),(6,s6)):
    G = eligibility(sig)
    eligible,failed,ids = analyze(G,Q,n==6)
    print("period 3; sectors",n,"primitive necklaces eligible",eligible,
          "one-period coloring",eligible-failed,"without one-period coloring",failed,
          "minimal failures" if n==6 else "",len(ids) if n==6 else "",flush=True)
    del G
del Q
print("tables complete, seconds",round(time.monotonic()-start,1),flush=True)

# For each minimal eligible quotient failure, try common rooted closed
# walks of lengths 2 and 3 in the three-sector transfer relation.
X,Y,U,Z = np.indices((10,)*4).reshape(4,-1)
@lru_cache(None)
def rows(j,z,back):
    a,b,c,d,e,f = V[z]-1
    M = (allow[a,X,U]&allow[b,Y,Z]&allow[c,X,Y]&allow[d,Y,U]&
         allow[e,0,X]&allow[f,j,Y]).reshape(100,100)
    return tuple(int.from_bytes(row,'little') for row in pack(M.T if back else M))

@lru_cache(120000)
def step(mask,j,z,back):
    rr = rows(j,z,back)
    out = 0
    while mask:
        bit = mask & -mask
        out |= rr[bit.bit_length()-1]
        mask ^= bit
    return out

def common(a,b,c):
    for j in J:
        A,Ct = rows(j,a,False),rows(j,c,True)
        for s in reps[j]:
            if not A[s] or not Ct[s]:
                continue
            F = step(step(A[s],j,b,False),j,c,False)
            R = step(step(Ct[s],j,b,True),j,a,True)
            if F & R and (step(step(F,j,a,False),j,b,False) & step(R,j,c,True)):
                return True
    return False

np.random.default_rng(20261203).shuffle(ids)
bad = []
tested = 0
for key in ids:
    a,rem = divmod(int(key),P*P)
    b,c = divmod(rem,P)
    if not common(a,b,c):
        bad.append((a,b,c))
    tested += 1
    if tested%256==0 and time.monotonic()-start>248:
        break
print("minimal primitive period-3 words tested",tested,"out of",len(ids),
      "common-root certificates",tested-len(bad),"unresolved",len(bad),
      "examples",[(S[a],S[b],S[c]) for a,b,c in bad[:6]],flush=True)
```

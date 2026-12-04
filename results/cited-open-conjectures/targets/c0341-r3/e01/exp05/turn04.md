```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
S = list(product((1,2,3), repeat=6))
V = np.array(S, dtype=np.int16)
P = len(S)

# With a binary sector alphabet we can exhaust all 265356 unordered
# alphabet choices at once, not just sample longer words.
@lru_cache(None)
def signatures(n):
    adj = [[] for _ in range(2*n+2)]
    for i in range(n):
        x,y,u,v = 2*i,2*i+1,2*((i+1)%n),2*((i+1)%n)+1
        for k,(s,t) in enumerate(((x,u),(y,v),(x,y),(y,u),(2*n,x),(2*n+1,y))):
            adj[s].append((t,6*i+k))
            adj[t].append((s,6*i+k))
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

@lru_cache(None)
def length_sum(ks):
    return V[:,list(ks)].sum(axis=1,dtype=np.int16) if ks else np.zeros(1,np.int16)

def eligible(word,n):
    p = len(word)
    sig = {tuple(sorted(6*word[(i//6)%p]+i%6 for i in path)) for path in signatures(n)}
    g = np.ones((P,P),dtype=bool)
    for path in sig:
        a = length_sum(tuple(i for i in path if i<6))
        b = length_sum(tuple(i-6 for i in path if i>=6))
        d = a[:,None]+b
        g &= (d%2==0)|(d>=7)
    return g

C = [i for i in range(32) if i.bit_count()==2]
D = np.array(C)
rel = np.where(D[:,None]==D,2,np.where((D[:,None]&D)==0,0,1))
allow = (None,rel==0,rel!=0,rel!=2)
J = [int(np.flatnonzero(rel[0]==r)[0]) for r in (2,1,0)]
def roots(j):
    fs = []
    for p in permutations(range(5)):
        f = [C.index(sum(1<<p[t] for t in range(5) if c>>t&1)) for c in C]
        if f[0]==0 and f[j]==j:
            fs.append(f)
    return [s for s in range(100) if all(s<=10*f[s//10]+f[s%10] for f in fs)]
reps = {j:roots(j) for j in J}
x,y,u,v = np.indices((10,)*4).reshape(4,-1)

@lru_cache(None)
def rows(j,z,back):
    a,b,c,d,e,f = S[z]
    M = (allow[a][x,u]&allow[b][y,v]&allow[c][x,y]&allow[d][y,u]&
         allow[e][0,x]&allow[f][j,y]).reshape(100,100)
    B = np.packbits(M.T if back else M,axis=1,bitorder='little')
    return tuple(int.from_bytes(row,'little') for row in B)

@lru_cache(350000)
def step(mask,j,z,back):
    rr = rows(j,z,back)
    out = 0
    while mask:
        bit = mask & -mask
        out |= rr[bit.bit_length()-1]
        mask ^= bit
    return out

def advance(mask,j,sub,back):
    for z in sub:
        if not mask:
            break
        mask = step(mask,j,z,back)
    return mask

def closed(word,common):
    mid = len(word)//2
    left,right = word[:mid],word[mid:][::-1]
    for j in J:
        A,B = rows(j,left[0],False),rows(j,right[0],True)
        for s in reps[j]:
            if not A[s] or not B[s]:
                continue
            U = advance(A[s],j,left[1:],False)
            R = advance(B[s],j,right[1:],True)
            if U & R:
                return True
            if common and U and R:
                F = advance(U,j,word[mid:],False)
                T = advance(R,j,left[::-1],True)
                if F & T and advance(F,j,left,False) & advance(T,j,right,True):
                    return True
    return False

# Independent four-state transfer, now actually computing the dual
# lower certificate W/A with uniform integer weights for every word.
def uniform_sectors():
    E = np.zeros((P,4,4,4),dtype=np.int16)
    for z,lengths in enumerate(S):
        for h,s,t in product(range(4),repeat=3):
            X,Y,U,Z,H,J = s&1,s>>1,t&1,t>>1,h&1,h>>1
            es = ((X,U),(Y,Z),(X,Y),(Y,U),(H,X),(J,Y))
            w = X+Y
            for d,(l,r) in zip(lengths,es):
                if d==1 and l and r:
                    w = -2000
                    break
                if d==2:
                    w += (not l and not r)
                if d==3:
                    w += (not (l and r))
            E[z,h,s,t] = w
    return E

E = uniform_sectors()
def mul(M,N):
    return np.maximum.reduce([M[:,:,:,t,None]+N[:,:,None,t,:] for t in range(4)])
def best_uniform(pairs,pattern):
    best = None
    for i in range(0,len(pairs),256):
        a,b = pairs[i:i+256].T
        mats = [E[a],E[b]]
        T = mats[pattern[0]]
        for k in pattern[1:]:
            T = mul(T,mats[k])
        size = sum(V[[a,b][k]].sum(axis=1)-4 for k in pattern)
        for m,R in ((2,mul(T,T)),):
            for mm,M in ((2,R),(3,mul(R,T))):
                A = (np.diagonal(M,axis1=2,axis2=3).max(axis=2)+[0,1,1,2]).max(axis=1)
                W = 2+mm*size
                # Cross-products, including for ranking, are exact.
                idx = 0
                for q in range(1,len(a)):
                    if W[q]*A[idx] > W[idx]*A[q]:
                        idx = q
                w,alpha = int(W[idx]),int(A[idx])
                if best is None or w*best[1]>best[0]*alpha:
                    best = (w,alpha,S[a[idx]],S[b[idx]],mm)
    return best

# Ensure descent to a cheaper eligible word in turn 3 is valid even
# when 3->1 reductions reach a constant triple instead of a primitive one.
w = (0,0,0)
g,g1 = eligible(w,6),eligible(w,3)
cc = Counter()
for a in np.flatnonzero(g.diagonal()):
    word = (int(a),)*3
    q = closed(word,False)
    cc[bool(g1[a,a]),q,q or closed(word,True)] += 1
print("constant triples (eligible m=1, quotient coloring, all m>=2 certified):",dict(cc),flush=True)

for p in (4,5,6):
    for w in product(range(2),repeat=p):
        if any(w>=w[i:]+w[:i] for i in range(1,p)):
            continue
        if time.monotonic()-start>235:
            print("stopping between complete patterns, seconds",round(time.monotonic()-start,1),flush=True)
            raise SystemExit
        g = eligible(w,2*p)
        g1 = eligible(w,p)
        assert not np.any(g1 & ~g)
        pairs = np.argwhere(np.triu(g,k=1))
        best = best_uniform(pairs,w)
        cnt = Counter()
        bad = []
        for aa,bb in pairs:
            a,b = int(aa),int(bb)
            word = tuple((a,b)[t] for t in w)
            q = closed(word,False)
            cnt["quotient"] += q
            cnt["eligible1"] += int(g1[a,b])
            cnt["failed1"] += bool(g1[a,b]) and not q
            ok = q or closed(word,True)
            cnt["failed23"] += not ok
            if (not ok or (g1[a,b] and not q)) and len(bad)<4:
                bad.append((S[a],S[b],bool(g1[a,b]),ok))
        print("pattern",''.join(map(str,w)),"eligible(m>=2)",len(pairs),
              dict(cnt),"unresolved examples",bad,"best uniform (W,A,S0,S1,m)",best,
              "elapsed",round(time.monotonic()-start,1),flush=True)
```

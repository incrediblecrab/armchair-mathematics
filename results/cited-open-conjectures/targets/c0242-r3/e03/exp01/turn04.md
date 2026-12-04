```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

NS = (8226,8227,8228,8194,8229,8196,8206,8207,8246)
deadline = monotonic() + 275

def initial(n):
    H, C = n-7993, 4001
    k = np.arange(H+1)
    patterns = [(0,1),(0,-1)]
    if n not in (8194,8246):
        patterns += [(1,0),(-1,0)]
    z = 1-2*(k%2)
    patterns += [(z,0),(-z,0)] if n%2==0 else [(0,z),(0,-z)]
    P = []
    for d,s in patterns:
        for mid in (-1,1):
            row = np.zeros((2,n//2+1),np.int8)
            row[0,:H+1],row[1,:H+1],row[1,C:] = d,s,mid
            P.append(row)
    return H,C,np.stack(P)

def weights(n,p):
    r,h = divmod(n,p)
    k = list(range(h+1))
    v = [1]
    for u in range(h):
        v.append(-v[-1]*(h-u)*pow(u+1,-1,p)%p)
    if r==2:
        mid = list(range(p,n//2+1))
        v += [-2*v[i-p]%p for i in mid]
        k += mid
    k,v = np.array(k,np.int32), np.array(v,np.int64)
    x = (2*k.astype(np.int64)-n)%p
    d = v*(1 if n%2 else x)%p
    s = v*(x if n%2 else 1)*np.where(2*k==n,1,2)%p
    W = [np.column_stack((a,a*x*x%p)).astype(np.int32) for a in (d,s)]
    return k,W

def table(V,p):
    x,y,mask,neg = [np.zeros(1,np.int32) for _ in range(4)]
    for i,(a,b) in enumerate(V):
        bit = 1<<i
        x = np.concatenate((x,(x+a)%p,(x-a)%p))
        y = np.concatenate((y,(y+b)%p,(y-b)%p))
        mask = np.concatenate((mask,mask|bit,mask|bit))
        neg = np.concatenate((neg,neg,neg|bit))
    return x,y,mask,neg

class Limit(Exception):
    pass

def signed_targets(T,p):
    ids, unique = [], {}
    for a,b in T:
        t = int(a),int(b)
        u = (-t[0])%p,(-t[1])%p
        key = min(t,u)
        ids.append((unique.setdefault(key,len(unique)),key!=t))
    return ids,list(unique)

def lookup(V,T,p):
    ids,targets = signed_targets(T,p)
    m = len(V)
    if m>=24 and len(targets)>16:
        raise Limit("too many large targets")
    g = m//2
    x,y,mask,neg = table(V[:g],p)
    keys = x*p+y
    del x,y
    perm = np.argsort(keys,kind="stable")
    keys,mask,neg = keys[perm],mask[perm],neg[perm]
    del perm
    dense = m>=24 and p<4500
    if dense:
        first = np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1].astype(np.int32)
        count = np.diff(np.r_[first,np.int32(len(keys))]).astype(np.int32)
        bucket = np.zeros(p*p,np.int32)
        bucket[keys[first]] = np.arange(1,len(first)+1,dtype=np.int32)
        del keys
    a,b,rm,rn = table(V[g:],p)
    results = []
    for t,u in targets:
        if monotonic()>deadline:
            raise Limit("clock")
        masks,negs,total = [],[],0
        for st in range(0,len(a),150000):
            sl = slice(st,st+150000)
            wanted = ((t-a[sl])%p)*p + (u-b[sl])%p
            if dense:
                bi = bucket[wanted]
                ix = np.flatnonzero(bi)
                ids0 = bi[ix]-1
                lo,ct = first[ids0],count[ids0]
            else:
                low = keys.searchsorted(wanted)
                counts = keys.searchsorted(wanted,'right')-low
                ix = np.flatnonzero(counts)
                lo,ct = low[ix],counts[ix]
            N = int(ct.sum())
            if not N:
                continue
            total += N
            if total>2500000:
                raise Limit("single target cap")
            if N==len(ix):
                ii,jj = ix+st,lo
            else:
                ii = np.repeat(ix,ct)+st
                jj = np.repeat(lo,ct)+np.arange(N)-np.repeat(ct.cumsum()-ct,ct)
            masks.append(mask[jj] | (rm[ii]<<g))
            negs.append(neg[jj] | (rn[ii]<<g))
        empty = np.empty(0,np.int32)
        results.append((np.concatenate(masks) if masks else empty,
                        np.concatenate(negs) if negs else empty))
    return ids,results

def step(P,k,W,new,p):
    I = k[new]; m = len(I)
    T = [(-(P[:,i,k]@W[i]))%p for i in (0,1)]
    if not m:
        return P[(T[0]==0).all(1)&(T[1]==0).all(1)]
    di,Dr = lookup(W[0][new],T[0],p)
    si,Sr = lookup(W[1][new],T[1],p)
    Ssorted = []
    for sm,sn in Sr:
        order = np.argsort(sm,kind="stable")
        Ssorted.append((sm[order],sn[order]))
    del Sr
    full = (1<<m)-1
    bits = 1<<np.arange(m,dtype=np.int32)
    parts,total = [],0
    for row,(i,dsign),(j,ssign) in zip(P,di,si):
        dm,dn = Dr[i]
        sm,sn = Ssorted[j]
        wanted = full^dm
        lo = sm.searchsorted(wanted)
        ct = sm.searchsorted(wanted,'right')-lo
        ix = np.flatnonzero(ct)
        N = int(ct[ix].sum())
        if not N:
            continue
        total += N
        if total>6000:
            raise Limit("Boolean row cap")
        c = ct[ix]
        dx = np.repeat(ix,c)
        sx = np.repeat(lo[ix],c)+np.arange(N)-np.repeat(c.cumsum()-c,c)
        Q = np.broadcast_to(row,(N,)+row.shape).copy()
        for axis,supp,neg,flip in ((0,dm[dx],dn[dx],dsign),(1,sm[sx],sn[sx],ssign)):
            val = ((supp[:,None]&bits)!=0).astype(np.int8)-2*((neg[:,None]&bits)!=0).astype(np.int8)
            Q[:,axis,I] = -val if flip else val
        assert np.all(np.abs(Q[:,0,I])+np.abs(Q[:,1,I])==1)
        for axis in (0,1):
            assert not np.any((Q[:,axis,k]@W[axis])%p)
        parts.append(Q)
    assert total>=2
    return np.concatenate(parts)

def regular(P,H,C):
    return int(np.count_nonzero(
        (P[:,:,2:H+1]==P[:,:,:H-1]).all(axis=(1,2)) &
        (P[:,:,C+1:]==P[:,:,C:-1]).all(axis=(1,2))))

def size(n,p,H,C):
    r,h = divmod(n,p)
    return max(0,min(h,C-1)-H)+(max(0,C-max(H+1,p)) if r==2 else 0)

def order(n,H,C):
    todo = set(map(int,primerange(n//3+1,n+1)))
    while todo and H+1<C:
        p = min(todo,key=lambda p:(size(n,p,H,C),n%p,-p))
        m = size(n,p,H,C)
        yield p,m
        todo.remove(p)
        r,h = divmod(n,p)
        H = max(H,h)
        if r==2:
            C = min(C,p)

def exact(n,P):
    results = []
    for row in P:
        d,s = row
        F = []
        for k in range(n+1):
            u = min(k,n-k)
            F.append((1+int(s[u])+(int(d[u]) if k==u else -int(d[u])))//2)
        assert set(F)<= {0,1}
        if min(F)==max(F):
            continue
        M = [0]*4
        a = 1
        for k,f in enumerate(F):
            if f:
                for j in range(4):
                    M[j] += a*k**j
            if k<n:
                a = -a*(n-k)//(k+1)
        if not any(M):
            results.append(([i for i,f in enumerate(F) if f],M))
    return results

base = list(order(8226,233,4001))
print("8226 complete greedy schedule: max new pairs",max(m for p,m in base),
      "events with >=24 new pairs",[(p,m) for p,m in base if m>=24],flush=True)

for n in NS:
    if monotonic()>deadline: break
    H,C,P = initial(n)
    peak = len(P); last_regular = (H,C,len(P)); events = 0
    for p,m in order(n,H,C):
        if m>27 or monotonic()>deadline:
            print("STOP",n,"next",p,m,"clock",monotonic()>deadline,flush=True)
            break
        k,W = weights(n,p)
        new = (k>H)&(k<C)
        assert m==int(new.sum())
        try:
            Q = step(P,k,W,new,p)
        except Limit as e:
            print("STOP",n,p,m,str(e),flush=True)
            break
        if m>=23 or len(P)>100 or len(Q)>100:
            print("join",n,p,"new pairs",m,"Boolean rows",len(P),"->",len(Q),flush=True)
        P=Q
        r,h=divmod(n,p); H=max(H,h)
        if r==2: C=min(C,p)
        peak=max(peak,len(P)); events+=1
        if len(P)<=12 and regular(P,H,C)==len(P):
            last_regular=(H,C,len(P))
        if H+1>=C:
            winners=exact(n,P)
            print("EXHAUSTED",n,"nonconstant four-integer-zero profiles",winners,flush=True)
            break
    print("frontier",n,H,C,"rows",len(P),"regular",regular(P,H,C),
          "last wholly regular",last_regular,"peak",peak,"events",events,flush=True)
```

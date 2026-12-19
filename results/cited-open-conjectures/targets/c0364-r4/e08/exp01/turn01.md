```python
import os, tempfile, time
from pathlib import Path

src = r'''
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np
import time

def sums(x):
    s = [0]
    for v in x:
        s += [a + v for a in s]
    return s

def bits(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def horn_tables():
    H = {1: []}
    for r in range(2, 9):
        h = []
        for k in range(1, r):
            sets = []
            for t in combinations(range(r), k):
                p = tuple(t[j]-j for j in reversed(range(k)))
                sets.append((sum(1 << i for i in t), sum(p), sums(p)))
            bysize = {}
            for K, d, z in sets:
                bysize.setdefault(d, []).append((K,z))
            for I, a, x in sets:
                for J, b, y in sets:
                    for K, z in bysize.get(a+b, ()):
                        if all(z[w] <= x[u]+y[v] for u,v,w in H[k]):
                            h.append((I,J,K))
        H[r] = h
    return H

H = horn_tables()

def subsets_matrix(parts):
    a = np.asarray(parts, dtype=np.int16).T
    s = np.empty((1 << len(a), a.shape[1]), dtype=np.int16)
    s[0] = 0
    for i, v in enumerate(a):
        u = 1 << i
        s[u:2*u] = s[:u] + v
    return s

def bound_tables(h, a, b, n, packed):
    # For inner products: tau(K) <= min_I,J A(I)+B(J).
    # For packed triples: tau(J) > max_I,K nu(K)-lambda(I).
    groups = {}
    for i,j,k in h:
        key, uv = (j,(k,i)) if packed else (k,(i,j))
        groups.setdefault(key, []).append(uv)
    tests = []
    levels = np.arange(n+3)[:,None]
    for key, uv in groups.items():
        u,v = np.array(uv).T
        if packed:
            lim = (a[u]-b[v]).max(axis=0)
            ok = levels > lim
        else:
            lim = (a[u]+b[v]).min(axis=0)
            ok = levels <= lim
        tests.append((key, [int.from_bytes(row.tobytes(),"little")
                            for row in np.packbits(ok, axis=1, bitorder="little")]))
    tests.sort(key=lambda t: min(t[0].bit_count(), (len(groups)+2).bit_length()-1-t[0].bit_count()))
    return tests

def bounded_parts(total, rows, width):
    if rows == 1:
        if 0 <= total <= width:
            yield (total,)
        return
    for x in range(min(total,width), (total+rows-1)//rows-1, -1):
        for p in bounded_parts(total-x,rows-1,x):
            yield (x,)+p

def pack(A,C,B):
    la = (B[0]+C[0],)*len(A) + (B[0],)*len(C) + (0,)*len(B)
    nu = tuple(i+j for i,j in zip(la,A+C+B))
    return la,nu

@lru_cache(maxsize=100000)
def lr(B,A,T):
    # Exact ballot skew tableaux of T/B, grouping equal entries in each row.
    m,k = len(T),len(A)
    B = B+(0,)*(m-len(B))
    if len(B)!=m or any(b>t for b,t in zip(B,T)) or sum(T)!=sum(B)+sum(A):
        return 0
    @lru_cache(None)
    def row(i,used,prev):
        if i==m:
            return int(used==A)
        d=T[i]-B[i]
        upper=B[i-1]-B[i] if i else sum(T)
        def fill(j,rem,cap,x):
            if j==k:
                if rem: return 0
                return row(i+1,tuple(u+v for u,v in zip(used,x)),x)
            hi=min(rem, cap, A[j]-used[j])
            if j: hi=min(hi,used[j-1]-used[j])
            lo=rem if j==k-1 else 0
            return sum(fill(j+1,rem-v,cap-v+prev[j],x+(v,))
                       for v in range(lo,hi+1))
        return fill(0,d,upper,())
    return row(0,(0,)*k,(0,)*k)

def sub(t,z):
    s=list(t)
    for i in z: s[i]-=1
    return tuple(s)

def pairs_for(r,n,width):
    def shapes(k):
        return [v[::-1] for v in combinations_with_replacement(range(1,width+1),k)]
    C=(1,1) if r==6 else (2,)
    D={}
    for b in shapes(r-3): D.setdefault(sum(b),[]).append(b)
    return [(a,b) for a in shapes(3) for b in D.get(n-sum(a),())
            if b[0]+C[0]>=4 and a[0]+C[0]+b[0]-b[-1]>=4]

def grade(r,n,width=8):
    C=(1,1) if r==6 else (2,)
    pairs=pairs_for(r,n,width)
    cnt=Counter()
    examples=[]
    if not pairs: return cnt,examples
    pA,pB=zip(*pairs)
    pad=lambda a,k:a+(0,)*(k-len(a))
    a=subsets_matrix([pad(p,r) for p in pA])
    b=subsets_matrix([pad(p,r) for p in pB])
    inner=bound_tables(H[r],a,b,n,False)
    la,nu=zip(*(pack(A,C,B) for A,B in pairs))
    outer=bound_tables(H[8],subsets_matrix(nu),subsets_matrix(la),n,True)
    allbits=(1<<len(pairs))-1
    large=bits([max(l[0]-l[-1],v[0]-v[-1])>=7 for l,v in zip(la,nu)])
    @lru_cache(None)
    def support(t):
        s=sums(t)
        mask=allbits
        for k,tab in inner:
            mask &= tab[s[k]]
            if not mask: break
        return mask
    for t in bounded_parts(n+2,r,min(2*width+C[0],n+2)):
        corners=tuple(i for i,v in enumerate(t) if v>(t[i+1] if i+1<r else 0))
        if len(corners)<4 or t[0]<4: continue
        s=sums(pad(t,8))
        ok=allbits if t[0]>=7 else large
        for k,tab in outer:
            ok &= tab[s[k]]
            if not ok: break
        if not ok: continue
        cnt["eligible four-corner triples"]+=ok.bit_count()
        Z=list(combinations(corners,2))
        if r==6:
            # The vertical Pieri table also includes the last two rows of an equal run.
            Z.extend((i-1,i) for i in corners if i and t[i-1]==t[i])
        else:
            Z.extend((i,i) for i in corners if t[i]-(t[i+1] if i+1<r else 0)>=2)
        P={}
        one=two=three=four=0
        for z in Z:
            p=ok & support(sub(t,z))
            P[z]=p
            four |= three&p
            three |= two&p
            two |= one&p
            one |= p
        exactly=three & ~four
        if not exactly: continue
        cnt["exactly three positive channels"]+=exactly.bit_count()
        if r==6:
            hit=0
            for i,j,k,l in combinations(corners,4):
                hit |= (P[i,j]&P[k,l])|(P[i,k]&P[j,l])|(P[i,l]&P[j,k])
            hit &= exactly
            cnt["disjoint support pattern"]+=hit.bit_count()
            work=[(hit,None)]
        else:
            work=[]
            for tri in combinations(corners,3):
                i,j,k=tri
                match=exactly & P[i,j]&P[j,k]&P[i,k]
                if not match: continue
                cnt["triangle support pattern"]+=match.bit_count()
                for v in corners:
                    if v in tri: continue
                    F=sum(1<<u for u in tri+(v,))
                    q=match
                    # At double scale the Horn bounds double exactly. Divide the
                    # inequality by two and round its left side UP, not down.
                    for K,tab in inner:
                        q &= tab[s[K] - ((K&F).bit_count()//2)]
                        if not q: break
                    cnt["positive fourth-corner tests"]+=q.bit_count()
                    work.append((q,tri+(v,)))
                if not examples and match:
                    x=match
                    for _ in range(min(4,match.bit_count())):
                        bit=x&-x; x-=bit
                        A,B=pairs[bit.bit_length()-1]
                        tab=[(z,lr(B,A,sub(t,z))) for z in Z]
                        if sum(w for _,w in tab)==3:
                            examples.append(("triangle control",A,C,B,t,tab))
                            break
        for mask,F in work:
            while mask:
                bit=mask&-mask; mask-=bit
                idx=bit.bit_length()-1
                A,B=pairs[idx]
                if any(lr(B,A,sub(t,z))!=1 for z in Z if P[z]&bit): continue
                tab=[(z,lr(B,A,sub(t,z))) for z in Z]
                assert sum(w for _,w in tab)==3
                if F:
                    d=lambda p:tuple(2*v for v in p)
                    extra=lr(d(B),d(A),sub(d(t),F))
                    assert extra>0
                else:
                    extra="two ballot words on four distinct columns"
                print("HIT",A,C,B,t,la[idx],nu[idx],tab,F,extra,flush=True)
                cnt["certificates"]+=1
    support.cache_clear()
    return cnt,examples

def run(first=8,last=58,width=8,budget=225):
    start=time.monotonic()
    totals={6:Counter(),7:Counter()}
    saved={6:False,7:False}
    for n in range(first,last+1):
        for r in (6,7):
            z,ex=grade(r,n,width)
            totals[r].update(z)
            if ex and not saved[r]:
                print("CONTROL (row indices zero-based)",ex[0],flush=True)
                saved[r]=True
        if n%5==0 or n==last or time.monotonic()-start>budget:
            print("through |A|+|B| =",n,"seconds",round(time.monotonic()-start,1),
                  "domino",dict(totals[6]),"row",dict(totals[7]),flush=True)
        if time.monotonic()-start>budget:
            print("resume at",n+1,flush=True)
            return
'''
path = Path(tempfile.mkdtemp(prefix="pieri_screen_"))/"screen.py"
path.write_text(src)
print("screen source", path, flush=True)
scope = {}
exec(compile(src,str(path),"exec"),scope)
print("Horn inequalities by rank", [len(scope["H"][n]) for n in range(1,9)], flush=True)
# Small independent tableau checks, including a non-Pieri multiplicity.
assert scope["lr"]((2,1),(2,1),(3,2,1)) == 2
assert scope["lr"]((2,2,1,1),(2,2,1,1),(3,3,2,2,1,1)) == 3
scope["run"](first=6)
```

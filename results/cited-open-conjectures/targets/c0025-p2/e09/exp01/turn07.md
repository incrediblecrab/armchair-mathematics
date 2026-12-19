```python
from fractions import Fraction
from itertools import combinations
from math import prod
from collections import Counter
import random
import numpy as np

def scan():
    rng = random.Random(2025)
    M23, M22, McL, Co3 = 10200960, 443520, 898128000, 495766656000
    f = sum(1<<j for j in (0,1,5,6,7,9,11))
    code = [0]
    for j in range(12):
        c = f<<j
        c |= (c.bit_count()%2)<<23
        code += [a^c for a in code]
    octads = [a for a in code if a.bit_count()==8]
    octset = set(octads)
    def bits(t): return [i for i in range(24) if t>>i&1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = next(a for a in octads if a>>23)
    inside, outside = bits(O), bits(O^((1<<24)-1))
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycle):
        p = list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a] = b
        by = {sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s] = by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        assert all(mask(p[i] for i in bits(a)) in octset for a in octads)
        return p
    # In unscaled Leech coordinates w=(1^23,5). The 276 points
    # are unordered decompositions w=x+(w-x) into minimal vectors.
    w = np.ones(24,dtype=np.int8)
    w[23] = 5
    X = np.zeros((276,24),dtype=np.int8)
    for i in range(23): X[i,i]=X[i,23]=4
    heptads = [bits(a) for a in octads if a>>23]
    for i,B in enumerate(heptads): X[i+23,B]=2
    ix = {v.tobytes():i for i,row in enumerate(X) for v in (row,w-row)}
    assert len(heptads)==253 and len(ix)==552
    def perm(Y):
        p = np.array([ix[v.tobytes()] for v in Y],dtype=np.uint16)
        assert len(set(p))==276
        return p
    def coord(p): return perm(X[:,np.argsort(p)])
    circ = [(j+1)%23 for j in range(23)]+[23]
    seven = [i for i in inside if i!=23]
    m23 = [coord(circ),coord(lift(seven[:3])),coord(lift(seven))]
    def sext(Y,T):
        t = mask(T)
        blocks = [bits(t)]+[bits(a^t) for a in octads if a&t==t]
        assert len(blocks)==6
        Z = Y.copy()
        for i,B in enumerate(blocks):
            s = Y[:,B].sum(axis=1,keepdims=True)
            assert not np.any(s%2)
            Z[:,B] = (1 if i==0 else -1)*(Y[:,B]-s//2)
        return Z
    r = seven[0]
    p = lift([r,23,seven[1]])
    allx = np.vstack([w,X])
    for triple in combinations([i for i in range(23) if i!=r],3):
        Y = sext(sext(allx,[23,*triple]),[r,*triple])[:,np.argsort(p)]
        assert np.array_equal(Y[0],w)
        extra = perm(Y[1:])
        if max(extra[:23])>=23: break
    else: raise ArithmeticError("no nonmonomial Conway generator")
    co3 = m23+[extra]
    I = np.arange(276,dtype=np.uint16)
    def orbit(gs,b,E):
        queue = [b]
        tr = {b:E}
        for y in queue:
            for g in gs:
                z = int(g[y])
                if z not in tr:
                    tr[z]=g[tr[y]]
                    queue.append(z)
        return queue,tr
    def schreier(gs,b,E,num):
        pts,tr = orbit(gs,b,E)
        inv = {y:np.argsort(a).astype(np.uint16) for y,a in tr.items()}
        out = []
        for _ in range(12*num):
            y,g = rng.choice(pts),rng.choice(gs)
            s = inv[int(g[y])][g[tr[y]]]
            if np.any(s!=E): out.append(s)
            if len(out)==num: break
        return out
    m22 = schreier(m23,0,I,7)
    assert all(g[0]==0 and max(g[:23])<23 for g in m22)
    st = schreier(co3,0,I,30)
    for a in st:
        b = a[m22[0][np.argsort(a)]]
        if max(b[1:23])>=23: break
    else: raise ArithmeticError("failed to leave M22 inside McL")
    mcl = m22[:3]+[b]
    # Store whole translated subsets, not the elements of a sporadic group.
    def subsets(gs,seed,limit):
        h = np.array(sorted(seed),dtype=np.uint16).tobytes()
        lookup = {h:0}
        queue = [h]
        for s in queue:
            v = np.frombuffer(s,dtype=np.uint16)
            for g in gs:
                t = np.sort(g[v]).tobytes()
                if t not in lookup:
                    if len(queue)==limit: return None,None
                    lookup[t]=len(queue)
                    queue.append(t)
        return np.frombuffer(b''.join(queue),dtype=np.uint16).reshape(len(queue),-1),lookup
    def stabilizer_reps(gs,base,order):
        # A complete transversal chain is certified by its product of
        # orbit lengths. Arrange the base in cycles of the class representative.
        e = np.arange(len(gs[0]),dtype=np.uint16)
        for attempt in range(6):
            size = order
            chain = []
            gg = gs
            for b in base:
                if size==1: break
                pts,tr = orbit(gg,b,e)
                if len(pts)==1: continue
                assert size%len(pts)==0
                size //= len(pts)
                chain.append((b,list(tr.values())))
                if size>1: gg = schreier(gg,b,e,25)
            if size==1: return chain
        raise ArithmeticError("incomplete stabilizer chain")
    def cycles(p):
        seen = set()
        cs = []
        for b in range(len(p)):
            if b in seen: continue
            c = []
            while b not in seen:
                c.append(b)
                seen.add(b)
                b = int(p[b])
            cs.append(c)
        return sorted(cs,key=len,reverse=True)
    def class_data(gens,basis,order):
        idx = {x:i for i,x in enumerate(basis)}
        sm = [np.array([idx[int(g[x])] for x in basis],dtype=np.uint16) for g in gens]
        e = np.arange(len(basis),dtype=np.uint16)
        stabilizer_reps(sm,range(len(basis)),order)
        rows = []
        total = 0
        big = I
        small = e
        for it in range(3000):
            if it:
                for _ in range(9):
                    i = rng.randrange(len(sm))
                    small,big = sm[i][small],gens[i][big]
            cs = cycles(small)
            key = tuple(map(len,cs))
            def matcher(p,cs):
                base = sum(cs,[])
                ch = stabilizer_reps(sm,base,order)
                def count(q,once):
                    inv = np.argsort(p)
                    def go(i,t):
                        if i==len(ch): return int(np.array_equal(t[p],q[t]))
                        b,ts = ch[i]
                        earlier = base[:base.index(b)]
                        prev = int(inv[b])
                        z = int(q[t[prev]]) if prev in earlier else -1
                        ans = 0
                        for a in ts:
                            if z!=-1 and t[a[b]]!=z: continue
                            v = t[a]
                            if any(v[p[j]]!=q[v[j]] for j in earlier if p[j] in earlier):
                                continue
                            ans += go(i+1,v)
                            if once and ans: break
                        return ans
                    return go(0,e)
                return count
            if any(k==key and fn(small,True) for k,fn,_,_ in rows): continue
            if np.array_equal(small,e):
                fn = lambda q,once:int(np.array_equal(q,e))
                cent = order
            else:
                fn = matcher(small,cs)
                cent = fn(small,False)
            assert cent>0 and order%cent==0
            c = order//cent
            rows.append((key,fn,big.copy(),c))
            total += c
            assert total<=order
            if total==order:
                print("complete stabilizer ordinary classes:",len(rows),"order",order,flush=True)
                return [(g,c) for k,fn,g,c in rows]
        raise ArithmeticError("ordinary classes incomplete")
    def check(name,N,H,gens,seed,n,K,basis):
        sets,lookup = subsets(gens,seed,n)
        if sets is None or len(sets)!=n:
            print(name,"subset orbit mismatch",None if sets is None else len(sets),flush=True)
            return
        assert n*H==N
        print(name,"subset orbit",n,flush=True)
        classes = class_data(K,basis,H)
        def fixed(g):
            return int(np.count_nonzero(np.all(np.sort(g[sets],axis=1)==sets,axis=1)))
        fy = [(fixed(g),c) for g,c in classes]
        assert min(y for y,c in fy)>=1
        hist = Counter()
        for y,c in fy: hist[y] += c
        d = 1-sum(Fraction(c,H*y) for y,c in fy)
        assert all((n*c)%y==0 for y,c in hist.items()) and (N*d).denominator==1
        # Compute pairwise intersection numbers of the orbital matrices.
        # They commute iff the coset character is multiplicity-free.
        easy = K[:4]
        label = np.full(n,-1,dtype=np.int32)
        reps = []
        def indices(g,arr):
            mapped = np.sort(g[arr],axis=1)
            return np.fromiter((lookup[row.tobytes()] for row in mapped),dtype=np.int32,count=len(arr))
        perms = [indices(g,sets) for g in easy]
        for b0 in range(n):
            if label[b0]>=0: continue
            j = len(reps)
            reps.append(b0)
            label[b0]=j
            queue = [b0]
            for a in queue:
                for p in perms:
                    v = int(p[a])
                    if label[v]<0:
                        label[v]=j
                        queue.append(v)
        rank = sum(Fraction(y*c,H) for y,c in fy)
        if rank!=len(reps):
            print("need more stabilizer generators for orbital check",len(reps),"expected",rank,flush=True)
        else:
            # Traverse by generator layers in the short (276-point)
            # representation to obtain the inverse transversals.
            invs = [np.argsort(g).astype(np.uint16) for g in gens]
            ip = np.zeros((n,276),dtype=np.uint16)
            ip[0]=I
            seen = np.zeros(n,dtype=bool)
            seen[0]=True
            queue = [0]
            pp = [indices(g,sets) for g in gens]
            for a in queue:
                for g,p0 in zip(invs,pp):
                    v = int(p0[a])
                    if not seen[v]:
                        seen[v]=True
                        ip[v]=ip[a][g]
                        queue.append(v)
            assert len(queue)==n
            mf = True
            for j in reps:
                T = np.sort(ip[:,sets[j]],axis=1)
                lab2 = np.fromiter((label[lookup[row.tobytes()]] for row in T),dtype=np.int32,count=n)
                A = np.bincount(label*len(reps)+lab2,minlength=len(reps)**2).reshape(len(reps),-1)
                if np.any(A!=A.T):
                    mf=False
                    break
            print(name,"multiplicity-free",mf,flush=True)
        print(name,"rank",rank,"fixed-point histogram in H",dict(sorted(hist.items())),
              "D",N*d,"|G|",N,"delta",d,"325D-89|G|",325*N*d-89*N,flush=True)
    check("McL/M22",McL,M22,mcl,range(1,23),2025,m22,list(range(1,23)))
    check("Co3/M23",Co3,M23,co3,range(23),48600,m23,list(range(23)))
scan()
```

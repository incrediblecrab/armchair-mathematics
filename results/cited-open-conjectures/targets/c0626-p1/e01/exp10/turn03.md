```python
from functools import lru_cache
from itertools import product
from time import monotonic

# Check the intervening even exponents without assuming a Davenport
# formula or applying the p-group argument to a non-p-group.
def check(q, budget):
    start = monotonic()
    d = (q, q, q, q//2, q//2)
    M = 2*q-2
    pat = []
    for t in range(M+1):
        for v in product(*(range((-t) % n, M+1, n) for n in d)):
            for j in range(1, 6):
                z = j*q-t-sum(v)
                if 0 <= z <= M:
                    x = (z, *v, t)
                    pat.append((j, x, tuple(i for i,s in enumerate(x) if s)))
    pat.sort(key=lambda p:(p[0],len(p[2]),-sum(s*s for s in p[1])))
    whole = (1 << len(pat))-1
    masks = []
    for i in range(7):
        a = [0]*(M+1)
        for k,(_,x,_) in enumerate(pat):
            a[x[i]] |= 1 << k
        for z in range(1,M+1):
            a[z] |= a[z-1]
        masks.append(a)

    def canon(c):
        def one(a,b):
            order = (0,*sorted((1,2,3),key=lambda i:(a[i],b[i])),
                     *sorted((4,5),key=lambda i:(a[i],b[i])),6)
            return tuple(a[i] for i in order)+tuple(b[i] for i in order)
        return min(one(c[:7],c[7:]),one(c[7:],c[:7]))

    def layer(i):
        return tuple(q//2-1 if s in (0,4,5) and i!=s else q-1 for s in range(7))
    roots = sorted({canon(layer(i)+layer(k)) for i,k in product((0,4,5), repeat=2)})
    done = []
    for b in range(5):
        # Greedily remove simple q-zeros: q identical terms, or q/2
        # of each of two different low-order points in the same color.
        # If b>=5 we are done. Otherwise the residual belongs to a root;
        # ANY (5-b)q,...,5q zero in it pads to 5q with removed blocks.
        L = (10-b)*q-6
        mask = whole ^ ((1<<sum(j<5-b for j,_,_ in pat))-1)
        nodes = 0

        @lru_cache(12000)
        def witness(c):
            a,f = c[:7],c[7:]
            s = mask
            for i in range(7):
                s &= masks[i][a[i]+f[i]]
            while s:
                bit = s & -s
                s -= bit
                j,x,nz = pat[bit.bit_length()-1]
                low = [0]*7
                high = [0]*7
                for i in nz:
                    low[i] = max(0,x[i]-a[i])
                    high[i] = min(x[i],f[i])
                delta = ((x[6]%2)*(q//2)-sum(low)) % q
                if sum(low)+delta > sum(high):
                    continue
                for i in sorted(nz,key=lambda i:high[i]-low[i], reverse=True):
                    z = min(delta,high[i]-low[i])
                    low[i] += z
                    delta -= z
                w = tuple(x[i]-low[i] for i in range(7))+tuple(low)
                assert delta==0 and sum(w)==j*q and j>=5-b
                assert all(0<=v<=u for v,u in zip(w,c))
                assert (sum(w[7:])+(q//2)*(w[6]+w[13]))%q==0
                assert all((w[i]+w[i+7]+w[6]+w[13])%n==0 for i,n in enumerate(d,1))
                return w

        @lru_cache(200000)
        def cover(c):
            nonlocal nodes
            nodes += 1
            if nodes%64==0 and monotonic()-start>budget:
                raise TimeoutError
            w = witness(c)
            if w is None:
                return c
            l,r = 0,max(c)+1
            while r-l>1:
                h = (l+r)//2
                inner = tuple(max(0,z-h) for z in c)
                u = witness(inner) if sum(inner)>=(5-b)*q else None
                if u is None:
                    r = h
                else:
                    l,w = h,u
            slack = sum(c)-L
            for i,z in enumerate(w):
                if z and c[i]-z+1<=slack:
                    u = cover(canon(c[:i]+(z-1,)+c[i+1:]))
                    if u is not None:
                        return u
        try:
            for root in roots:
                hole = cover(root)
                if hole is not None:
                    print("RESIDUAL HOLE (not yet a counterexample)",q,b,L,hole,flush=True)
                    return
            done.append(nodes)
            print("covered q,b,boxes",q,b,nodes,flush=True)
        except TimeoutError:
            print("partial q,b,boxes",q,b,nodes,flush=True)
            return
        finally:
            witness.cache_clear()
            cover.cache_clear()
    print("ALL TABLES EXCLUDED, no Olson assumption:",q,done,flush=True)

for q,seconds in [(10,75),(12,87),(14,112)]:
    check(q,seconds)
```

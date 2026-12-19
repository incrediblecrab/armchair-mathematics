```python
from functools import lru_cache
from math import comb, gcd
from random import Random

rng = Random(117903)

def probe(r, s, attempts):
    k = r+s
    def C(a,b):
        return comb(a,b) if 0 <= b <= a else 0

    @lru_cache(None)
    def matrix(a,b):
        return tuple(tuple((u,C(r-v,u)*C(s-a+v,b-u))
                           for u in range(max(0,b-s+a-v),min(b,r-v)+1))
                     if 0 <= a-v <= s else ()
                     for v in range(r+1))

    def step(vec,a,b):
        nxt = [0]*(r+1)
        for v,(entries,z) in enumerate(zip(matrix(a,b),vec)):
            if z:
                for u,w in entries:
                    nxt[u] += z*w
        return nxt

    def bounds(A,E,cap):
        # t is the change in the odd height adjacent to the cut.
        lo,hi = -k,k
        for i,a in enumerate(A):
            top = min(cap if i==0 else k-E[i-1], k-E[i])
            p,q = -a,top-a
            if (len(A)-1-i)%2:
                p,q = -q,-p
            lo,hi = max(lo,p),min(hi,q)
        assert lo <= 0 <= hi
        return lo,hi

    def side(A,E,left,lo,hi):
        cap = r if left else s
        ans = []
        for t in range(lo,hi+1):
            v = None
            for i,(a,e) in enumerate(zip(A,E)):
                h = a + (-t if (len(A)-1-i)%2 else t)
                if i==0:
                    v = [0]*(r+1)
                    v[h if left else 0] = C(cap,h)
                else:
                    v = step(v,E[i-1],h)
                v = step(v,h,e)
            if not left:
                for u in range(r+1):
                    den = C(r,u)*C(s,E[-1]-u)
                    if den:
                        v[u],rem = divmod(v[u],den)
                        assert rem==0
                    else:
                        assert v[u]==0
            ans.append(v)
        return ans

    checked = affected = interior = tests = obstructed = 0
    best = example = None
    for _ in range(attempts):
        n = rng.choice([7,7,9,9,11,15,21,33,49,97])
        m = n//2
        ell = rng.choice([1,m,(m+1)//2,rng.randint(1,m)])
        a0 = rng.randint(1,r)
        am = rng.randint(1,s)
        # E_i complements have size T_i. Going A_(i-1) -> T_i -> A_i
        # adds b_i labels and removes d_i labels. Bias toward the exact
        # threshold at which all a0 original labels can first be removed.
        D = a0+rng.choice([-min(a0,3),-min(a0,2),-1,-1,0,0,1,2])
        B = D+am-a0
        if B < 0:
            continue
        pools = [list(range(m)), list(range(max(0,ell-4),min(m,ell+3))),
                 sorted({0,ell-1,m-1,rng.randrange(m)})]
        pool = rng.choice(pools)
        adds, drops = [0]*m,[0]*m
        for _ in range(D):
            drops[rng.choice(pool)] += 1
        for _ in range(B):
            adds[rng.choice(rng.choice([pool,pool,pools[0]]))] += 1
        A,E = [a0],[]
        for b,d in zip(adds,drops):
            T = A[-1]+b
            if T>k or T<d:
                break
            E.append(k-T)
            A.append(T-d)
        if len(E)!=m:
            continue
        assert A[-1]==am
        X,Y = A[:ell], A[ell:][::-1]
        U,V = E[:ell], E[ell-1:][::-1]
        xl,xh = bounds(X,U,r)
        yl,yh = bounds(Y,V,s)
        if xh-xl+yh-yl<2:
            continue
        L,R = side(X,U,True,xl,xh),side(Y,V,False,yl,yh)
        c = [0]*(len(L)+len(R)-1)
        missing = [0]*len(c)
        excess = sum(A)+sum(E)-m*k
        for i,l in enumerate(L):
            for j,w in enumerate(R):
                value = sum(a*b for a,b in zip(l,w))
                over = excess+(len(X)%2)*(xl+i)+(len(Y)%2)*(yl+j)
                assert (value==0)==(over>0), (r,s,A,E,i,j,value,over)
                c[i+j] += value
                missing[i+j] += int(value==0)
        checked += 1
        obstructed += sum(missing)
        nonzero = [i for i,v in enumerate(c) if v]
        if len(nonzero)<3:
            continue
        affected += any(missing)
        p,z = nonzero[0],nonzero[-1]
        qmin = X[-1]+Y[-1]-k+xl+yl
        h = [0]+[v for pair in zip(A,E) for v in pair]+[A[-1],0]
        alpha = [h[i]+h[i+2]-d for i,d in enumerate([r]+[k]*(n-2)+[s])]
        alpha[2*ell-1] = 'q'
        for i in range(p+1,z):
            a,v,b = c[i-1:i+2]
            if not v or v*v<a*b:
                print("DEFECT n,r,s,j,alpha,qmin,c,blocked pairs per q",
                      n,r,s,2*ell,alpha,qmin,c,missing,flush=True)
                return False
            tests += 1
            if not missing[i]:
                continue
            interior += 1
            num,den = v*v,a*b
            if best is None or num*best[1]<den*best[0]:
                g=gcd(num,den)
                best=(num//g,den//g,n,2*ell)
            size = (n,max(c),len(c))
            if example is None or size<example[0]:
                example=(size,(n,r,s,2*ell,alpha,qmin,c,missing))
    print("r,s",r,s,"slices checked",checked,"blocked pairs",obstructed,
          "obstructed slices with >=3 positive q",affected,"interior triples",tests,
          "interior triples with blocked center contribution",interior,
          "min ratio on those (num,den,n,j)",best,flush=True)
    if example is not None and r<=4:
        print("example n,r,s,j,alpha,qmin,c,blocked pairs per q:",example[1],flush=True)
    return True

for r,s,count in [(1,1,2500),(1,8,3500),(2,3,4000),(3,7,4000),
                  (4,4,4000),(6,12,3500),(10,10,2500),(12,24,1800),
                  (20,30,1000)]:
    if not probe(r,s,count):
        break
```

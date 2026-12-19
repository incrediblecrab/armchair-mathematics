```python
from functools import lru_cache
from math import comb
from time import monotonic

# Certify whole coefficient slices, rather than evaluating F at sample weights.
# Use the ranked p-block bound to prune, then compute the surviving layers of
# 12^g (2g+n-1)! X^2 F in polarized jet variables.
def experiment(p, Q, seconds):
    start = monotonic()
    s, G = (p-1)//2, (p-1)*Q//2
    Nmax = 2*G+Q
    width = (Q+1).bit_length()
    mask = (1 << width)-1
    v, f = [0]*(Nmax+1), [0]
    for j in range(1,Nmax+1):
        if j%p == 0:
            v[j] = 1+v[j//p]
        f.append(f[-1]+v[j])
    choose = [[comb(i,j) for j in range(i+1)] for i in range(Nmax+1)]
    odd = [1]
    for h in range(1,G+1):
        odd.append(odd[-1]*(2*h-1))
    neg = -10**5

    # Whole-run cancellation: count one power per disjoint consecutive
    # p-block with k=s. Final exponential has no merger denominator.
    rank = [[neg]*(G+1) for _ in range(p)]
    rank[0][0] = 0
    base = [[f[2*h]-f[h] for h in range(G+1)]]
    for m in range(1,Q+1):
        nxt = [[neg]*(G+1) for _ in range(p)]
        for r, row in enumerate(rank):
            for h,x in enumerate(row):
                if x==neg:
                    continue
                for k in range(G-h+1):
                    rr = (r+1)%p if k==s else 0
                    a = x+f[k]+v[m+2*(h+k)]-(k==s and r==p-1)
                    if a>nxt[rr][h+k]:
                        nxt[rr][h+k]=a
        rank=nxt
        best=[max(z) for z in zip(*rank)]
        base.append([])
        for h in range(G+1):
            bound = max(best[h-k]+f[k] for k in range(h+1))
            q = h//s
            base[m].append(max(0,f[2*h+m]-min(bound,q+f[q])))

    def splits(h,m):
        N=2*h+m
        for a in range((m-1)//2+1):
            b=m-1-a
            for i in range((h//2 if a==b else h)+1):
                j=h-i
                B=choose[N-1][2*i+a]
                bv=f[N-1]-f[2*i+a]-f[2*j+b]
                yield (a,i),(b,j),B,bv,a==b and i==j

    # Scalar lower bounds for every intermediate labeled polynomial.
    for m in range(1,Q+1):
        for h in range(G+1):
            L=base[m][h]
            z=base[m][h-1]+v[2*h+m-1] if h else 10**5
            if z>L:
                for (a,i),(b,j),_,bv,_ in splits(h,m):
                    z=min(z,base[a][i]+base[b][j]+bv)
                    if z<=L:
                        break
                base[m][h]=max(L,z)

    def digits(key):
        while key:
            off=((key & -key).bit_length()-1)//width*width
            c=(key>>off)&mask
            yield off,c
            key-=c<<off

    @lru_cache(maxsize=100000)
    def cv(key):
        return sum(f[c] for _,c in digits(key))

    def compact(z,e):
        M=p**e
        out={}
        for k,x in z.items():
            x%=M
            if x:
                d=cv(k)
                if d<e and x%p**(e-d):
                    out[k]=x
        return out

    class Limit(Exception):
        pass

    def check(size=0):
        if monotonic()-start>seconds or size>180000:
            raise Limit

    def D(z,e):
        dest={}
        for key,x in z.items():
            for off,c in digits(key):
                k=key+(mask<<off)
                dest[k]=dest.get(k,0)+c*x
        check(len(dest))
        return compact(dest,e)

    @lru_cache(maxsize=1800)
    def jet(m,h,e):
        if e<=base[m][h]:
            return {}
        check()
        if not m:
            return {1<<(width*3*h):odd[h]%p**e}
        if e>base[m][h]+1:
            jet(m,h,e-1)
        M=p**e
        N=2*h+m
        z={}
        for (a,i),(b,j),B,bv,same in splits(h,m):
            l,r=base[a][i],base[b][j]
            if bv+l+r>=e:
                continue
            U=jet(a,i,e-bv-r)
            if not U:
                continue
            V=jet(b,j,e-bv-base[a][i])
            if not V:
                continue
            c=B*(pow(2,-1,M) if same else 1)%M
            if len(U)*len(V)>12000000:
                raise Limit
            for idx,(key,x) in enumerate(U.items()):
                if idx%64==0:
                    check(len(z))
                cx=c*x
                for k,y in V.items():
                    w=key+k
                    z[w]=z.get(w,0)+cx*y
        z=D(compact(z,e),e)
        if h and v[N-1]+base[m][h-1]<e:
            ee=e-v[N-1]
            w=jet(m,h-1,ee)
            for _ in range(3):
                w=D(w,ee)
            for k,y in w.items():
                z[k]=z.get(k,0)+(N-1)*y
        z=compact(z,e)
        if not z:
            base[m][h]=max(base[m][h],e)
        else:
            d=min(cv(k)+vsmall(x) for k,x in z.items())
            base[m][h]=max(base[m][h],d)
        return z

    def vsmall(x):
        d=0
        while x%p==0:
            d+=1
            x//=p
        return d

    for q in range(p,Q+1):
        g=s*q
        needed=[]
        bad=[]
        try:
            for m in range(q+1):
                e=f[2*g+m]-q
                if e<=base[m][g]:
                    continue
                needed.append((m,e))
                z=jet(m,g,e)
                if z:
                    key,x=next(iter(z.items()))
                    ds=[(off//width,c) for off,c in digits(key)]
                    from math import factorial, prod
                    residue=x*prod(factorial(c) for _,c in ds)%p**e
                    bad.append((m,e,len(z),ds,residue))
        except Limit:
            print("RESOURCE LIMIT, not a result:",p,q,"at m",m,
                  "elapsed",round(monotonic()-start,1),flush=True)
            break
        print("p,q,g",p,q,g,"non-scalar tests (m,precision)",needed,
              "nonzero H slices",bad,"seconds",round(monotonic()-start,1),flush=True)
        if bad:
            break
    jet.cache_clear()
    cv.cache_clear()

experiment(5,25,143)
experiment(7,21,140)
```

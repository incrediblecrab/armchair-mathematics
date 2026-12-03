```python
from pathlib import Path
src = r'''
from functools import cache
from itertools import accumulate, combinations
from collections import Counter, defaultdict
from math import comb, factorial
from time import monotonic

@cache
def parts(n, cap):
    if n == 0: return ((),)
    return tuple((i,)+u for i in range(min(n,cap),0,-1) for u in parts(n-i,i))

@cache
def hooks(p):
    return Counter((w-j,1+sum(v>=j for v in p[i+1:]))
                   for i,w in enumerate(p) for j in range(1,w+1))

def star(p,w,N):
    return tuple(w-v for v in reversed(p+(0,)*(N-len(p))) if w!=v)

def hard(n):
    rows = []
    for L in parts(n,n):
        for M in parts(n,n):
            if not all(x>=y for x,y in zip(accumulate(L),accumulate(M))): continue
            w,N=L[0],len(M)
            S,T=star(L,w,N),star(M,w,N)
            if sum(S)>12 and hooks(L)-hooks(S): rows.append((L,M,S,T))
    return rows

@cache
def choices(mask,r):
    bits=[1<<i for i in range(mask.bit_length()) if mask>>i&1]
    return tuple(sum(u) for u in combinations(bits,r))

def hhl(L):
    # French diagram; attacking pairs oriented in top-to-bottom reading order.
    cells=[(i,j) for i in reversed(range(len(L))) for j in range(L[i])]
    n=len(cells); full=(1<<n)-1
    Q=sum(comb(w,2) for w in L)
    B=sum(i*w for i,w in enumerate(L))
    stride=1+Q
    bias=sum(comb(w,2) for w in L[1:])
    vals=[]
    for z,(i,j) in enumerate(cells):
        att=sum(1<<v for v,(i2,j2) in enumerate(cells)
                if (i2==i and j2>j) or (i2==i-1 and j2<j))
        down=(1<<cells.index((i-1,j))) if i else 0
        arm=L[i]-1-j
        leg1=1+sum(w>j for w in L[i+1:])
        vals.append([32*((att&R).bit_count()+
                         ((arm+leg1*stride) if i and not down&R else 0))
                     for R in range(full+1)])
    @cache
    def V(mask,g):
        if not mask: return 1
        ans=0
        for U in choices(mask,g[0]):
            R=mask^U; shift=0; v=U
            while v:
                bit=v&-v; v-=bit
                shift+=vals[bit.bit_length()-1][R]
            ans+=V(R,g[1:])<<shift
        return ans
    out={}
    for g in parts(n,n):
        x=V(full,g)
        assert not x% (1<<(32*bias))
        x>>=32*bias
        buf=x.to_bytes(4*stride*(B+1),'little')
        terms={(i%stride,i//stride):a for i,(a,) in
               enumerate(__import__('struct').iter_unpack('<I',buf)) if a}
        mass=factorial(n)
        for v in g: mass//=factorial(v)
        assert sum(terms.values())==mass
        out[g]=terms
    V.cache_clear()
    return out

# Construct P_mu(t) in the h basis by triangular vertical-strip Pieri inversion.
BITS=160
BASE=1<<BITS

@cache
def eh(r):
    if r==0: return {():1}
    ans=Counter()
    for i in range(1,r+1):
        for g,c in eh(r-i).items():
            ans[tuple(sorted(g+(i,),reverse=True))]+=(-1)**(i-1)*c
    return dict(ans)

@cache
def gb(n,r):
    if r==0 or r==n: return 1
    return gb(n-1,r-1)+BASE**r*gb(n-1,r)

@cache
def Ph(M):
    if not M: return {():1}
    r=len(M); n=sum(M)
    nu=tuple(w-1 for w in M if w>1)
    out=Counter()
    for g,a in Ph(nu).items():
        for h,b in eh(r).items():
            out[tuple(sorted(g+h,reverse=True))]+=a*b
    for eta in parts(n,n):
        if eta==M or len(eta)<len(nu): continue
        if not all(x-(nu[i] if i<len(nu) else 0) in (0,1) for i,x in enumerate(eta)): continue
        coef=1
        for j,mult in Counter(eta).items():
            d=sum(x>=j for x in eta)-sum(x>=j for x in nu)
            coef*=gb(mult,d)
        for g,v in Ph(eta).items(): out[g]-=coef*v
    return {g:x for g,x in out.items() if x}

def digits(x):
    # Exact balanced Kronecker decoding.
    if not x: return {}
    raw=x.to_bytes((x.bit_length()+BITS)//BITS*(BITS//8),'little',signed=True)
    ans={}; carry=0
    for i in range(0,len(raw),BITS//8):
        z=int.from_bytes(raw[i:i+BITS//8],'little')+carry
        carry=(z+BASE//2)//BASE
        z-=carry*BASE
        if z: ans[i//(BITS//8)]=z
    assert carry==int(x<0)
    return ans

@cache
def bval(M):
    x=1
    for v in Counter(M).values():
        for j in range(1,v+1): x*=1-BASE**j
    return x

def gen(n):
    start=monotonic()
    rows=hard(n); groups=defaultdict(list)
    for L,M,S,T in rows: groups[L].append(M)
    allA={}
    # l1 bound: HHL fillings <= n! per content; each HL P monomial
    # coefficient has l1 <= n! 2^n; m->p via set partitions <= n!;
    # p->h via log(sum h_i z^i) <= 4^n; b_mu has l1 <= 2^n.
    assert len(parts(n,n))*factorial(n)**3*16**n < BASE//2
    for L,Ms in groups.items():
        H=hhl(L)
        # Each HL tableau box exponent <= leg+1.  The t-degrees of
        # P_mu and b_mu are each bounded by n+n(mu).
        B=sum(i*w for i,w in enumerate(L))
        stride=1+B+max(2*(n+sum(i*w for i,w in enumerate(M))) for M in Ms)
        hv={g:sum(v<<(BITS*(a*stride+b)) for (a,b),v in arr.items()) for g,arr in H.items()}
        for M in Ms:
            x=bval(M)*sum(v*hv[g] for g,v in Ph(M).items())
            A={divmod(i,stride):v for i,v in digits(x).items()}
            assert A and max(a for a,b in A)<=sum(comb(w,2) for w in L)
            if L==M:
                prod={(0,0):1}
                for a,b in hooks(L).elements():
                    tmp=Counter(prod)
                    for (i,j),v in prod.items(): tmp[i+a,j+b]-=v
                    prod={u:v for u,v in tmp.items() if v}
                assert prod==A
            assert {b:v for (a,b),v in A.items() if a==0} == (digits(bval(M)) if L==M else {})
            allA[L,M]=A
    print('n',n,'sources',len(groups),'numerators',len(allA),
          'terms',sum(map(len,allA.values())),'seconds',round(monotonic()-start,2),flush=True)
    return allA
'''
Path("rc_hhl_v1.py").write_text(src)
import rc_hhl_v1 as r, pickle
for n in [9,10]:
    A=r.gen(n)
    Path(f"rc_num_{n}.pkl").write_bytes(pickle.dumps(A))
    L,M=next(iter(A))
    print("first source",L,M,"q,t degrees",tuple(map(max,zip(*A[L,M]))))
```

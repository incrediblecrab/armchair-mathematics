```python
from collections import Counter
from functools import cache
from math import gcd
from time import monotonic

# F excludes the root. T=T1=D+y, and 2*T2=T^2+K+xz+y^2.
# [T,T2]=xyz*(Euler+1). Thus moving a doubleton one place to
# the left increases F coefficientwise, even inside a fixed prefix/suffix.
# Keep b+c <= H in x^(n-b-c)y^b z^c; neither transfer lowers b+c.
def run(d,e,block_limit,budget):
    start=monotonic()
    H=2*d+2*e
    S=[(b,c) for b in range(H+1) for c in range(H-b+1)]
    idx={s:i for i,s in enumerate(S)}
    initial=(1,)+(0,)*(len(S)-1)
    def T(n,F):
        G=[0]*len(S)
        for (b,c),v in zip(S,F):
            if not v: continue
            if b: G[idx[b-1,c+1]]+=b*v
            if c: G[idx[b+1,c-1]]+=c*v
            if b+c<H: G[idx[b+1,c]]+=v
            if b+c+2<=H: G[idx[b+1,c+1]]+=(n-b-c)*v
        return tuple(G)
    def step(n,F,r):
        G=T(n,F)
        if r==1: return G
        G=list(T(n+1,G))
        for (b,c),v in zip(S,F):
            if not v: continue
            G[idx[b,c]]+=(b+c)*v
            if b+c<H: G[idx[b,c+1]]+=v
            if b+c+2<=H:
                G[idx[b+2,c]]+=(n-b+1)*v
                G[idx[b,c+2]]+=(n-c)*v
        assert all(v%2==0 for v in G)
        return tuple(v//2 for v in G)

    # Verify the exact swap identity at every retained coefficient.
    F=initial
    n=0
    for r in (1,2,2,1,1,2,1,2,2,1,2):
        A=T(n+2,step(n,F,2))
        B=step(n+1,T(n,F),2)
        assert all(v-w==((n+1)*F[idx[b-1,c-1]] if b*c else 0)
                   for (b,c),v,w in zip(S,A,B))
        F=step(n,F,r)
        n+=r

    def trim(f):
        j=len(f)
        while j and not f[j-1]: j-=1
        return tuple(f[:j])
    def prim(f):
        h=gcd(*f) if f else 1
        return tuple(x//h for x in f) if h else ()
    def rem(f,g):
        while len(f)>=len(g):
            a,b=f[-1],g[-1]
            h=[b*x for x in f]
            off=len(f)-len(g)
            for j,x in enumerate(g): h[off+j]-=a*x
            f=prim(trim(h))
        return f
    def strict(f,g):
        # f first for equal degrees; f surrounds g for difference one.
        f,g=prim(trim(f)),prim(trim(g))
        if not g or len(f)-len(g) not in (0,1): return False
        equal=len(f)==len(g)
        while len(g)>1:
            h=rem(f,g)
            if not equal: h=tuple(-x for x in h)
            if len(h)!=len(g)-1 or h[-1]<=0: return False
            f,g,equal=g,h,False
        return True
    def rootcount(f):
        f=prim(trim(f))
        if len(f)<=1:return 0
        # The signed remainder routine assumes a positive divisor LC;
        # flip both inputs as needed, then restore the numerator's sign.
        seq=[f,prim(tuple(j*f[j] for j in range(1,len(f))))]
        while len(seq[-1])>1:
            a,b=seq[-2:]
            h=rem(a,b if b[-1]>0 else tuple(-x for x in b))
            if not h:break
            seq.append(tuple(-x for x in h))
        v=lambda s:sum(x!=y for x,y in zip(s,s[1:]))
        pos=[a[-1]>0 for a in seq]
        neg=[sg if len(a)%2 else not sg for sg,a in zip(pos,seq)]
        return v(neg)-v(pos)+rootcount(seq[-1])
    def slices(F):
        return [tuple(F[idx[b,q-b]] for b in range(e,q+1,2)) for q in (H,H-1)]

    # A common prefix often makes the two sorted-tail bounds nearly equal.
    # Cache only relatively short runs so memory is bounded.
    @cache
    def origin(a,b):
        if b: return step(a+2*b-2,origin(a,b-1),2)
        if a: return T(a-1,origin(a-1,0))
        return initial
    def extreme(n,F,a,b,reverse):
        if not reverse and F is initial:
            return origin(a,b)
        seq=((2,b),(1,a)) if reverse else ((1,a),(2,b))
        for r,k in seq:
            for _ in range(k):
                F=step(n,F,r); n+=r
        return F
    tally=Counter()
    def classify(n,F,prefix,a,b):
        low=slices(extreme(n,F,a,b,False))
        high=slices(extreme(n,F,a,b,True)) if a*b else low
        assert all(v<=w for f,g in zip(low,high) for v,w in zip(f,g))
        if low==high:
            E,O=map(trim,low)
            if E and O:
                assert strict(O,E) if e else strict(E,O), (prefix,a,b,E,O)
            else:
                h=E or O
                assert not h or rootcount(h)==len(h)-1,(prefix,a,b,h)
            return True
        vertices=[]
        for f,g in zip(low,high):
            vertices.append([tuple((g if (j+k)%2 else f)[j] for j in range(len(f)))
                             for k in (0,1)])
        E,O=vertices
        if not all(strict(o,h) if e else strict(h,o) for h in E for o in O):
            return False
        # All E/O endpoint polynomials have the same alternating order.
        # Consequently their root bands are disjoint and alternate. On
        # t<0 the two checkerboard vertices bound every actual polynomial,
        # so the same signed separators certify every word in this box.
        return True
    def verify(n,F,prefix,a,b):
        from math import comb
        if classify(n,F,prefix,a,b):
            tally["boxes"]+=1
            tally["covered words"]+=comb(a+b,a)
            tally["max fixed prefix"]=max(tally["max fixed prefix"],len(prefix))
            return
        assert a*b
        if monotonic()-start>budget:
            raise TimeoutError
        verify(n+1,T(n,F),prefix+(1,),a-1,b)
        verify(n+2,step(n,F,2),prefix+(2,),a,b-1)
    from math import comb
    expected=0
    try:
        for B in range(1,block_limit+1):
            for b in range(B+1):
                a=B-b
                n=a+2*b
                if n%2!=e or n//2<d: continue
                verify(0,initial,(),a,b)
                expected+=comb(B,b)
            assert tally["covered words"]==expected
            if B%4==0 or B==block_limit:
                print("d,e,blocks through,words,boxes,max_prefix:",
                      d,e,B,expected,tally["boxes"],tally["max fixed prefix"],flush=True)
    except TimeoutError:
        print("budget reached at blocks, doubletons",B,b,
              "last completed block count",B-1,dict(tally),flush=True)
        return
    print("ALL FINITE EXCEPTIONS COVERED",d,e,dict(tally),flush=True)

for args in ((4,0,24,72),(4,1,31,72),(5,0,34,65),(5,1,47,65)):
    run(*args)
```

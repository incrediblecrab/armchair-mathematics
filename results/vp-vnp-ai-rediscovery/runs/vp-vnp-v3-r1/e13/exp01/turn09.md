```python
# Try to patch both remaining characteristics with the same bivariate
# construction: g = ((x+e)(y+e))^d, d=2 in char 3 and d=3 in char 2.
# Its budgets are 7 and 8 respectively. Test the Boolean sums against
# ALL circuits of sizes 9 and 10, including algebraic-closure scalars.
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import shutil, subprocess, tempfile
from sympy import Poly, groebner, symbols

cpp = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U = uint32_t;
int L,N,P,A[12],B[12];
unsigned char ins[12];
U S[12], target, mask=0x0f0f0f0fU;
U prod(U u,U v) {
    U w=0;
    while(u) {int i=__builtin_ctz(u); u&=u-1; w|=v<<i;}
    return w&mask;
}
U square2(U u) {
    return (u&1U)|((u&2U)<<1)|((u&256U)<<8)|((u&512U)<<9);
}
void label(int t) {
    if(t==N) {
        if((S[N-1]&target)==target) {
            std::putchar(N-L);
            std::fwrite(ins+L,1,N-L,stdout);
        }
        return;
    }
    int a=A[t], b=B[t], h=b*(b+1)+2*a;
    ins[t]=h;
    S[t]=(P==2 && a==b)?0:(S[a]|S[b]);
    label(t+1);
    ins[t]=h+1;
    S[t]=(P==2 && a==b)?square2(S[a]):prod(S[a],S[b]);
    label(t+1);
}
void wire(int t,int need,int upper) {
    if(t<L) {if(need==(1<<L)-1) label(L); return;}
    if(!(need&(1<<t))) return;
    need^=1<<t;
    int lo=(t>L && !(need&(1<<(t-1))))?t-1:0;
    for(int b=lo;b<t;++b) for(int a=0;a<=b;++a) {
        int h=b*(b+1)/2+a;
        if(h>upper) return;
        A[t]=a; B[t]=b;
        wire(t-1,need|(1<<a)|(1<<b),h);
    }
}
int main(int argc,char**argv) {
    L=std::atoi(argv[1]); int cap=std::atoi(argv[2]);
    P=std::atoi(argv[3]); target=std::strtoul(argv[4],nullptr,10);
    S[0]=2; S[1]=256; for(int i=2;i<L;++i) S[i]=1;
    for(N=2*L-1;N<=cap;++N) wire(N-1,1<<(N-1),999);
}
"""

pairs = [(a,b) for b in range(10) for a in range(b+1)]
zvars = symbols("c0:3")

def python_records(L,cap,p,target):
    # Portable equivalent of the compiled support screen.
    v = [2,256]+[1]*(L-2)+[0]*(cap-L)
    edges = [0]*cap
    codes = bytearray(cap)
    @lru_cache(32768)
    def pmul(u,v):
        w = 0
        while u:
            bit = u & -u
            w |= v << (bit.bit_length()-1)
            u ^= bit
        return w & 0x0f0f0f0f
    def label(t,n):
        if t==n:
            if v[t-1]&target==target:
                yield bytes(codes[L:n])
            return
        i = edges[t]
        a,b = pairs[i]
        u,w = v[a],v[b]
        v[t] = 0 if p==2 and a==b else u|w
        codes[t]=2*i
        yield from label(t+1,n)
        v[t] = (((u&1)|((u&2)<<1)|((u&256)<<8)|((u&512)<<9))
                if p==2 and a==b else pmul(u,w))
        codes[t]+=1
        yield from label(t+1,n)
    def wire(t,need,ub,n):
        if t<L:
            if need==(1<<L)-1:
                yield from label(L,n)
            return
        if not need&(1<<t):
            return
        need ^= 1<<t
        lo=t*(t-1)//2 if t>L and not need&(1<<(t-1)) else 0
        for i in range(lo,min(ub+1,t*(t+1)//2)):
            a,b=pairs[i]
            edges[t]=i
            yield from wire(t-1,need|(1<<a)|(1<<b),i,n)
    for n in range(2*L-1,cap+1):
        yield from wire(n-1,1<<(n-1),99,n)

def records(exe,L,cap,p,mask):
    if exe is None:
        yield from python_records(L,cap,p,mask)
        return
    data = subprocess.check_output([exe,str(L),str(cap),str(p),str(mask)])
    i = 0
    while i<len(data):
        n = data[i]
        yield data[i+1:i+1+n]
        i += n+1
    assert i==len(data)

def check(exe,p,d,m):
    T = {(i,j):(comb(d,i)*comb(d,j)+int(i==j==d))%p
         for i in range(d+1) for j in range(d+1)}
    mask = sum(1<<(i+8*j) for (i,j),c in T.items() if c)
    cap = m+2

    # A nonconstant output using both x,y and having nonzero constant term
    # requires x,y and >=1 scalar. Trim unused gates, merge repeated x,y
    # leaves and move all leaves first. A connected tape with L leaves has
    # >=2L-1 gates. Among available internal gates take one with least
    # (larger operand index,smaller operand index). Keys never decrease:
    # newly enabled gates use the gate just added. Thus wire's upper bound
    # only removes redundant topological orders.
    for k in range(1,(cap+1)//2-1):
        L = 2+k
        @lru_cache(16384)
        def op(f,g,times):
            out = {}
            if times:
                for a,c in f:
                    for b,h in g:
                        out[a+b] = (out.get(a+b,0)+c*h)%p
            else:
                for a,c in f+g:
                    out[a] = (out.get(a,0)+c)%p
            return tuple(sorted((a,c) for a,c in out.items() if c))

        def proper(f):
            eq = {}
            for e,c in f:
                ij = (e&255,(e>>8)&255)
                eq.setdefault(ij,{})[e>>16] = c
            for ij,c in T.items():
                row=eq.setdefault(ij,{})
                h=(row.get(0,0)-c)%p
                if h:
                    row[0]=h
                else:
                    row.pop(0,None)
            rows = [r for r in eq.values() if r]
            if any(r.keys()=={0} for r in rows):
                return False
            if not rows:
                return True
            if k==1 and p==2:
                g=0
                for r in rows:
                    h=sum(1<<j for j in r)
                    while h:
                        if g.bit_length()<h.bit_length():
                            g,h=h,g
                        else:
                            g ^= h<<(g.bit_length()-h.bit_length())
                    if g==1:
                        return False
                return True
            def decode(e):
                return tuple((e>>(8*i))&255 for i in range(k))
            ps=[Poly.from_dict({decode(e):c for e,c in r.items()},zvars[:k],modulus=p)
                for r in rows]
            if k==1:
                ps.sort(key=lambda t:t.degree())
                g=ps[0]
                for h in ps[1:]:
                    g=g.gcd(h)
                    if g.degree()==0:
                        return False
                return True
            gb=groebner([f.as_expr() for f in ps],*zvars[:k],modulus=p,order="grevlex")
            return not any(t.is_one for t in gb.polys)

        seen=set()
        count=0
        leaves=[((1<<(8*i),1),) for i in range(L)]
        for code in records(exe,L,cap,p,mask):
            count+=1
            vals=leaves.copy()
            for h in code:
                a,b=pairs[h//2]
                vals.append(op(vals[a],vals[b],h%2))
            f=vals[-1]
            if f not in seen:
                seen.add(f)
                if proper(f):
                    print("char",p,"FOUND proper ideal:",k,"scalars, operations",
                          [(pairs[h//2],"+*" [h%2]) for h in code],flush=True)
                    return
        print("char",p,"scalars",k,"support survivors",count,
              "distinct full parameter polynomials",len(seen),"all rejected",flush=True)
        op.cache_clear()
    print("PATCH:",p,"budget",m,"requires >",cap,"gates",flush=True)

# The support screen truncates to 0<=i,j<=3 and ignores cancellations
# except char-two self-addition/squaring. This is an upper support bound
# because exponents cannot decrease. The ideal test uses untruncated
# polynomials. Base 256 is safe: at most seven operations give degree <=128.
with tempfile.TemporaryDirectory() as td:
    cc = shutil.which("c++") or shutil.which("g++")
    exe = None
    if cc:
        src=Path(td)/"screen.cpp"
        src.write_text(cpp)
        exe=str(Path(td)/"screen")
        subprocess.run([cc,"-std=c++14","-O3",str(src),"-o",exe],check=True)
    check(exe,3,2,7)
    check(exe,2,3,8)
```

```python
from pathlib import Path
import tempfile, subprocess, sys

work = Path(tempfile.mkdtemp(prefix="lis-envelope-"))
print("checkpoint directory:", work, flush=True)

# Factor Gessel's even-symbol Gram determinant into its symmetric and
# antisymmetric blocks. With y=cos(theta), these are normalized Jacobi
# integrals of sizes l,h with weights (1+y)^alpha (1-y)^beta.
# For odd k the exponent pairs are (-1/2,-1/2),(1/2,1/2);
# for even k they are (1/2,-1/2),(-1/2,1/2).
#
# F_j(x) = E[e_j(2y) exp(2x sum y)]. Integration by parts with
# (1-y_i^2)e_{j-1}(y excluding i) gives
# (x d/dx + j*(alpha+beta+2*l+1-j)) F_j =
# x*(4*(l-j+1)*F_{j-1}+(j+1)*F_{j+1})
# +2*(alpha-beta)*(l-j+1)*F_{j-1}
# -4*(l-j+2)*(l-j+1)*F_{j-2}.
# Apply the product rule to the two blocks. The (0,0) entry at order
# 2s is (2s)![x^(2s)]F_0 G_0 = binom(2s,s) M(s,k).
(work/"mom.cpp").write_text(r'''
#include <gmp.h>
#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdlib>

struct Z {
    mpz_t z;
    Z(){mpz_init(z);}
    ~Z(){mpz_clear(z);}
    Z(const Z&)=delete;
};
int main(int argc,char** argv){
    int k=std::atoi(argv[1]), S=std::atoi(argv[2]), odd=k%2;
    int l=(k+1)/2,h=k/2,stride=h+4;
    std::vector<Z> prev((l+4)*stride), now((l+4)*stride);
    auto ix=[=](int j,int q){return (j+2)*stride+q+2;};
    FILE* out=std::fopen(argv[3],"wb");
    if(!out) return 1;
    for(int n=0;n<=2*S;n++){
        for(int j=0;j<=l;j++) for(int q=0;q<=(odd?h:j);q++){
            int t=ix(j,q);
            mpz_ptr v=now[t].z;
            if(odd && ((n+j+q)&1)) continue;
            if(!odd && q==j && (n&1)){mpz_set_ui(v,0);continue;}
            if(n==0 && j==0 && q==0){mpz_set_ui(v,1);continue;}
            const int a=l-j+1,b=h-q+1;
            mpz_mul_ui(v,prev[t-stride].z,4UL*a*n);
            mpz_addmul_ui(v,prev[t+stride].z,(j+1UL)*n);
            mpz_addmul_ui(v,prev[t-1].z,4UL*b*n);
            mpz_addmul_ui(v,prev[t+1].z,(q+1UL)*n);
            if(!odd){
                mpz_addmul_ui(v,now[t-stride].z,2UL*a);
                mpz_submul_ui(v,now[t-1].z,2UL*b);
            }
            if(j>=2) mpz_submul_ui(v,now[t-2*stride].z,4UL*(a+1)*a);
            if(q>=2) mpz_submul_ui(v,now[t-2].z,4UL*(b+1)*b);
            unsigned long d=n+j*(2*l+1-odd-j)+q*(2*h+1+odd-q);
            if(n<50 && !mpz_divisible_ui_p(v,d)){
                std::fprintf(stderr,"nonexact k,n,j,q=%d,%d,%d,%d\n",k,n,j,q);
                return 2;
            }
            mpz_divexact_ui(v,v,d);
            if(!odd && q<j){
                if((n+j+q)&1) mpz_neg(now[ix(q,j)].z,v);
                else mpz_set(now[ix(q,j)].z,v);
            }
        }
        if(!(n&1) && !mpz_out_raw(out,now[ix(0,0)].z)) return 3;
        prev.swap(now);
    }
    return std::fclose(out)!=0;
}
''')
subprocess.run(["g++","-O3","-std=c++17",str(work/"mom.cpp"),
                "-o",str(work/"mom"),"-l:libgmp.so.10"],check=True)

(work/"run.py").write_text(r'''
from pathlib import Path
import subprocess, sys, time
from math import comb, factorial
from contextlib import ExitStack
w=Path(__file__).resolve().parent
def path(k): return w/f"col{k}.raw"
def read(f):
    b=f.read(4)
    if not b: return None
    assert len(b)==4
    n=int.from_bytes(b,"big",signed=True)
    assert n>=0
    data=f.read(n)
    assert len(data)==n
    return int.from_bytes(data,"big")
# Independent RSK/Young-branching check for the normalization and both parities.
dims={():1}
ref=[]
for s in range(13):
    ref.append([comb(2*s,s)*sum(v*v for t,v in dims.items() if not t or t[0]<=k)
                for k in range(33)])
    nxt={}
    for t,v in dims.items():
        for i in range(len(t)+1):
            if i and i<len(t) and t[i]==t[i-1]: continue
            u=t[:i]+((t[i]+1,) if i<len(t) else (1,))+t[i+1:]
            nxt[u]=nxt.get(u,0)+v
    dims=nxt
start=time.monotonic()
last=0
for k in range(int(sys.argv[1]),33):
    if last and time.monotonic()-start+1.8*last+6>265:
        print("resume at k =",k,flush=True)
        break
    tick=time.monotonic()
    cap=min(k+2,32)**3//4+24
    subprocess.run([w/"mom",str(k),str(cap),path(k)],check=True)
    with path(k).open("rb") as f:
        assert all(read(f)==ref[s][k] for s in range(13)),("RSK mismatch",k)
    if k>=2:
        a,c=2*k-1,(k-1)**2
        zero=strict=negative=0
        with ExitStack() as stack:
            f,g,h=[stack.enter_context(path(i).open("rb")) for i in (k,k-1,k-2)]
            U,V,W=read(f),read(g),read(h)
            for s in range(cap):
                U1,V1=read(f),read(g)
                assert None not in (U,U1,V,V1,W),("cap insufficient",k,s)
                num,den=s+1,4*s+2
                if s>=k:
                    if (num*U1>den*max(a,c)*U and
                        num*U1-den*a*U>=den*max(0,c-a+1)*V):
                        print("k,N,negative,zero,strict,floor(1e6*(L-max)):",
                              k,s,negative,zero,strict,
                              10**6*(num*U1-den*max(a,c)*U)//(den*U),
                              "seconds",round(time.monotonic()-tick,2),flush=True)
                        break
                    gap=num*(U1-V1)-den*(a*U-(a-1)*V-W)
                    if gap<0:
                        if negative==0: print("first negative envelope at k,s =",k,s,flush=True)
                        negative+=1
                    elif gap==0: zero+=1
                    else: strict+=1
                U,V,W=U1,V1,read(h)
            else: raise ValueError(("increase cap",k))
        path(k-2).unlink()
    last=time.monotonic()-tick
else:
    print("ALL WIDTHS FINISHED",flush=True)
''')
subprocess.run([sys.executable,str(work/"run.py"),"0"],check=True)
```

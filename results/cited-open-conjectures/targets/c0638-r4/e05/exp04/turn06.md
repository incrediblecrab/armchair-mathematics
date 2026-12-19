```python
from concurrent.futures import ThreadPoolExecutor
from ctypes import CDLL, c_int, c_uint32
from math import comb, factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import prevprime

# Evaluate the two online convolutions blockwise: polynomials of degree <32
# multiply to degree <=62, so 63 evaluation points suffice over each CRT field.
src = r'''
#include <cstdint>
#include <vector>
#include <algorithm>
using U=uint32_t; using W=uint64_t; using V=std::vector<U>;
constexpr int B=32, E=2*B-1;
static inline W dot(const U*a,const U*b,int n) {
    W s=0; for(int i=0;i<n;++i)s+=W(a[i])*b[i]; return s;
}
extern "C" U calc(int n,int k,U p) {
    const int nb=n/B+1, first=k/B;
    V inv(n+k+2),pw(E*B),ip(E*E),poly(E+1),tmp(E);
    V h(n+B),b(n+B),c(n+B),f(n+B);
    V ec(E*nb),eh(E*nb),eb(E*nb),ef(E*nb);
    inv[1]=1; f[0]=1;
    for(int j=2;j<=n+k+1;j++) inv[j]=p-W(p/j)*inv[p%j]%p;
    poly[0]=1;
    for(int x=0;x<E;x++) {
        U v=1;
        for(int j=0;j<B;j++){pw[x*B+j]=v;v=W(v)*x%p;}
        for(int j=x+1;j>=0;j--)
            poly[j]=((j?poly[j-1]:0)+W(p-x)*poly[j])%p;
    }
    for(int x=0;x<E;x++) {
        tmp[E-1]=1;
        for(int j=E-2;j>=0;j--)tmp[j]=(poly[j+1]+W(x)*tmp[j+1])%p;
        U z=1;
        for(int j=1;j<=x;j++) z=W(z)*inv[j]%p;
        for(int j=1;j<E-x;j++) z=W(z)*inv[j]%p;
        if((E-1-x)&1) z=p-z;
        for(int j=0;j<E;j++) ip[j*E+x]=W(z)*tmp[j]%p;
    }
    U ch[B]={},cf[B]={}, wh[B+1]={},wf[B+1]={}, ph[E],pf[E];
    for(int q=0;q<nb;q++){
        wh[0]=wh[B];wf[0]=wf[B];
        for(int x=0;x<E;x++) {
            const int o=x*nb, lenH=q-2*first+1,lenF=q-first;
            ph[x]=lenH>0?dot(&ec[o+first],&eh[o+nb-1-q+first],lenH)%p:0;
            pf[x]=lenF>0?dot(&eb[o+first],&ef[o+nb-1-q+first],lenF)%p:0;
        }
        for(int t=0;t<B;t++) {
            wh[t+1]=(dot(&ip[t*E],ph,E)+ch[t])%p;
            wf[t+1]=(dot(&ip[t*E],pf,E)+cf[t])%p;
            ch[t]=t+B<E?dot(&ip[(t+B)*E],ph,E)%p:0;
            cf[t]=t+B<E?dot(&ip[(t+B)*E],pf,E)%p:0;
        }
        for(int t=0;t<B;t++){
            int r=B*q+t;
            if(r>n)break;
            if(!r)continue;
            if(r==k){
                U z=W(f[r-1])*inv[r]%p; h[r]=W(z)*z%p;
            }else if(r>k){
                U v=(wh[t]+2ULL*b[r-1]+4ULL*(p-h[r-1]))%p;
                h[r]=W(v)*inv[r-k]%p*inv[r+k]%p;
            }
            b[r]=W(h[r])*inv[r+1]%p;
            c[r]=(6ULL*h[r]+4ULL*(p-b[r]))%p;
            W v=wf[t];
            for(int j=0;j<B && j<r-k;j++) v+=W(f[j])*b[r-1-j];
            f[r]=(W(f[r-1]+p-v%p)*inv[r])%p;
        }
        if(q && q+1<nb) for(int x=0;x<E;x++){
            int o=x*nb;
            const U *u=&pw[x*B]; const int s=q*B;
            ef[o+nb-1-q]=dot(u,&f[s],B)%p;
            if(q>=first){
                ec[o+q]=dot(u,&c[s],B)%p; eb[o+q]=dot(u,&b[s],B)%p;
                eh[o+nb-1-q]=dot(u,&h[s],B)%p;
            }
        }
    }
    U nf=1;for(int j=1;j<=n;j++) nf=W(nf)*j%p;
    return W(f[n])*nf%p*nf%p;
}
'''
def one_site(n,j):
    r=n-j
    v=comb(2*n-1,r)*(-1 if r%2 else 1)
    total=v
    for h in range(r):
        a,b=2*(n-h)-1,r-h
        v,rem=divmod(-v*(n-h)**2*b*(a-b),(h+1)*a*(a-1))
        assert not rem
        total+=v
    return total

start=monotonic()
with TemporaryDirectory() as td, ThreadPoolExecutor(max_workers=4) as pool:
    path,lib=Path(td)/"blocks.cpp",Path(td)/"blocks.so"
    path.write_text(src)
    run(["c++","-O3","-march=native","-shared","-fPIC",str(path),"-o",str(lib)],check=True)
    calc=CDLL(str(lib)).calc
    calc.argtypes=[c_int,c_int,c_uint32]
    calc.restype=c_uint32
    def reconstruct(n,order):
        assert min(order)>=32 and n*(1<<50)<1<<64
        M,p=1,1<<25
        mods=[]
        bound=factorial(n)
        while M<=bound:
            p=int(prevprime(p))
            mods.append((p,M,pow(M,-1,p)))
            M*=p
        check=int(prevprime(p))
        print("n primes product_bits factorial_bits",n,len(mods),M.bit_length(),bound.bit_length(),flush=True)
        C={}
        printed=set()
        rowstart=monotonic()
        for idx,k in enumerate(order):
            if idx>=4 and monotonic()-start+1.15*(monotonic()-rowstart)/idx>285:
                break
            def chunk(offset):
                return [calc(n,k,p) for p,_,_ in mods[offset::4]]
            batches=list(pool.map(chunk,range(4)))
            x=0
            for i,(p,m,inv) in enumerate(mods):
                x+=m*((batches[i%4][i//4]-x)*inv%p)
            assert 0<=x<=bound and x%check==calc(n,k,check)
            C[k]=x
            print("finished k",k,"elapsed",round(monotonic()-start,1),flush=True)
            for j in sorted(C,reverse=True):
                if j in printed or not {j-2,j-1,j,j+1}<=C.keys():
                    continue
                u,v,w=(C[h]-C[h-1] for h in (j-1,j,j+1))
                D=v*v-u*w
                A=one_site(n,j)
                assert 0<v<=A and u>0 and w>0
                vals=(10**24*D//(v*v),10**24*D//(A*A))
                if (n,j)==(730,48):
                    assert vals==(170020864783166999065887,136740698759158774110620)
                print("j floors(10^24 D/P_j^2, 10^24 D/A_j^2) mass_triple_mod_1000000007",
                      j,*vals,tuple(y%1000000007 for y in (u,v,w)),flush=True)
                printed.add(j)
    reconstruct(730,[46,47,48,49])
    reconstruct(15626,[240,241,242,243,239,238,237,236,235,234,233])
```

```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from math import comb

# Rebuild the largest width certificate in a fresh directory. Use the full
# rectangular Jacobi recurrence (no symmetry shortcuts), checking the remainder
# of every division. Compare against the independent Gessel/Toda residues.
with TemporaryDirectory(prefix="lis-base-check-") as tmp:
    w = Path(tmp)
    (w/"check.cpp").write_text(r'''
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
struct Z {
    mpz_t v;
    Z(){mpz_init(v);}
    ~Z(){mpz_clear(v);}
    Z(const Z&)=delete;
};
int main(int argc,char** argv){
    int k=std::atoi(argv[1]), odd=k%2, l=(k+1)/2, h=k/2, stride=h+4;
    std::vector<Z> prev((l+4)*stride), cur((l+4)*stride);
    auto ix=[=](int j,int q){return (j+2)*stride+q+2;};
    for(int n=0;n<=2*7929;++n){
        for(int j=0;j<=l;++j) for(int q=0;q<=h;++q){
            int t=ix(j,q), a=l-j+1, b=h-q+1;
            mpz_ptr v=cur[t].v;
            if(!n && !j && !q){mpz_set_ui(v,1);continue;}
            if(odd && ((n+j+q)&1)){mpz_set_ui(v,0);continue;}
            mpz_mul_ui(v,prev[t-stride].v,4UL*a*n);
            mpz_addmul_ui(v,prev[t+stride].v,(j+1UL)*n);
            mpz_addmul_ui(v,prev[t-1].v,4UL*b*n);
            mpz_addmul_ui(v,prev[t+1].v,(q+1UL)*n);
            if(!odd){
                mpz_addmul_ui(v,cur[t-stride].v,2UL*a);
                mpz_submul_ui(v,cur[t-1].v,2UL*b);
            }
            if(j>=2) mpz_submul_ui(v,cur[t-2*stride].v,4UL*(a+1)*a);
            if(q>=2) mpz_submul_ui(v,cur[t-2].v,4UL*(b+1)*b);
            unsigned long d=n+j*(2*l+1-odd-j)+q*(2*h+1+odd-q);
            if(mpz_tdiv_q_ui(v,v,d)!=0){
                std::fprintf(stderr,"nonexact at k,n,j,q=%d,%d,%d,%d\n",k,n,j,q);
                return 1;
            }
        }
        if(!(n&1) && n>=2*7927) gmp_printf("%Zx\n",cur[ix(0,0)].v);
        cur.swap(prev);
    }
}
''')
    run(["g++","-O3","-std=c++17",str(w/"check.cpp"),"-o",str(w/"check"),
         "-l:libgmp.so.10"],check=True)
    ref = {31:[709149020,511521117,196971437],
           32:[785662351,552450071,144759272]}
    M = {}
    for k in (31,32):
        lines = run([str(w/"check"),str(k)],check=True,capture_output=True).stdout.splitlines()
        values = [int(x,16) for x in lines]
        assert [x % 998244353 for x in values] == ref[k]
        for s,x in enumerate(values,7927):
            M[s,k], rem = divmod(x,comb(2*s,s))
            assert rem == 0
        print("k, exact divisions and independent determinant residues matched:",k,flush=True)
    for s in (7927,7928):
        u,v,u1=M[s,32],M[s,31],M[s+1,32]
        g1,g2=u1-961*u,u1-63*u-899*v
        print("s, floor(10^6*(U_next-961U)/U), floor(10^6*(U_next-63U-899V)/U):",
              s,10**6*g1//u,10**6*g2//u)
        assert (g1>0 and g2>=0) == (s==7928)

N=[5,6,11,24,43,72,110,160,222,300,393,504,633,784,956,1152,1372,
   1620,1895,2200,2535,2904,3306,3744,4218,4732,5285,5880,6517,7200,7928]
count=sum(n-k for k,n in enumerate(N,2))
print("all finite width prefixes: comparisons, zero, strict",count,32,count-32)
```

```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess, time

work = Path(mkdtemp(prefix="chen_bessel_"))
src = r"""
#include <gmpxx.h>
#include <vector>
#include <map>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;

// u[j]=(j!)^2 [t^j] exp(t) K(k-1,k-1).
V one(int n,int k){
    V u(n+1),prev(5),v(5);
    for(long j=k;j<=n;j++){
        v[0]=0;
        for(int i=1;i<=4;i++) v[i]=j*v[i-1]-j*j*prev[i-1];
        Z rhs=v[3]+long(k)*(k-1)*v[2]-v[4]-j*j*(4*prev[2]+2*prev[1]);
        if(j==k) u[j]=1;
        else {
            Z den=Z(j)*j*(j-k)*(j+k-1);
            assert(mpz_divisible_p(rhs.get_mpz_t(),den.get_mpz_t()));
            mpz_divexact(u[j].get_mpz_t(),rhs.get_mpz_t(),den.get_mpz_t());
        }
        Z p=u[j];
        for(int i=0;i<=4;i++){ v[i]+=p; p*=j; }
        swap(prev,v);
    }
    return u;
}

// Coefficients of sum_m W[m]*(z+1/z-2)^m, by balanced integer packing.
struct Transform{
    int n; unsigned long B; Z base; map<int,Z> powers;
    Transform(int nn):n(nn){
        Z f; mpz_fac_ui(f.get_mpz_t(),n);
        B=(mpz_sizeinbase(f.get_mpz_t(),2)+3*n+128+63)/64*64;
        base=Z(1)<<B;
        powers[1]=(base-1)*(base-1);
        for(int i=2;i<=n;i*=2) powers[i]=powers[i/2]*powers[i/2];
    }
    Z pack(const V&w,int a,int s){
        if(s<=16){
            V c(2*s-1);
            for(int i=0;i<s;i++){
                unsigned long h=1;
                for(int j=0;j<=2*i;j++){
                    auto dst=c[s-1-i+j].get_mpz_t();
                    if(j%2) mpz_submul_ui(dst,w[a+i].get_mpz_t(),h);
                    else mpz_addmul_ui(dst,w[a+i].get_mpz_t(),h);
                    if(j<2*i) h=h*(2*i-j)/(j+1);
                }
            }
            Z p=0;
            for(int j=2*s-2;j>=0;j--){p<<=B;p+=c[j];}
            return p;
        }
        int d=1;while(2*d<s)d*=2;
        Z p=pack(w,a,d); p<<=B*(s-d);
        Z q=pack(w,a+d,s-d);
        mpz_addmul(p.get_mpz_t(),q.get_mpz_t(),powers.at(d).get_mpz_t());
        return p;
    }
    V operator()(const V&w){
        int m=n; while(m && w[m]==0)--m;
        Z p=pack(w,0,m+1);
        mpz_fdiv_r_2exp(p.get_mpz_t(),p.get_mpz_t(),B*(2*m+1));
        assert(GMP_NUMB_BITS==64);
        V out(n+2);
        size_t used=mpz_size(p.get_mpz_t());
        const mp_limb_t* data=mpz_limbs_read(p.get_mpz_t());
        for(int l=0;l<=m;l++){
            size_t pos=(m+l)*(B/64);
            if(pos<used) mpz_import(out[l].get_mpz_t(),min<size_t>(B/64,used-pos),-1,sizeof(mp_limb_t),0,0,data+pos);
            if(pos && mpz_tstbit(p.get_mpz_t(),pos*64-1))out[l]++;
            if(mpz_tstbit(p.get_mpz_t(),pos*64+B-1))out[l]-=base;
        }
        return out;
    }
};
void tail(V&v){for(int i=int(v.size())-2;i>=0;i--)v[i]+=v[i+1];}
int main(int argc,char**argv){
    int n=atoi(argv[1]),a=atoi(argv[2]),b=atoi(argv[3]);
    Transform trans(n);
    V co(n+1); Z c=1;
    for(long m=0;m<=n;m++){co[m]=c*c;c=c*(n-m)/(m+1);}
    V left=one(n,a-1),mid=one(n,a),lastE;
    auto edge=[&](const V&u,const V&v){
        V w(n+1);
        for(long m=0;m<n;m++){
            long j=n-m; w[m]=co[m]*j*j*(u[j-1]-v[j-1]);
        }
        return trans(w);
    };
    lastE=edge(left,mid);
    for(int k=a;k<=b;k++){
        V right=one(n,k+1),nextE=edge(mid,right),w(n+1),wd(n+1);
        for(long m=0;m<=n;m++){
            long j=n-m; w[m]=co[m]*mid[j];
            if(j) wd[m]=m*co[m]*(j*mid[j]-j*j*mid[j-1]);
        }
        V prod=trans(w),cross=trans(wd);tail(prod);tail(cross);
        Z sum=0;int nz=0;
        for(long l=k+1;l<=n;l++){
            long den=(l-k)*(l-k);
            Z sq=lastE[l]+nextE[l-1]-2*cross[l];
            assert(mpz_divisible_ui_p(sq.get_mpz_t(),den));
            Z pair=prod[l]-sq/den;
            assert(pair>=0 && pair<=mid[n] && (pair>0)==(k+l+1<=n));
            sum+=pair;nz+=(pair>0);
            if(n<=10)cout<<"pair "<<k<<" "<<l<<" "<<pair<<"\n";
        }
        Z u=mid[n],lo=max(Z(0),Z(u-sum)),gap=lo*lo-left[n]*right[n],scale;
        mpz_ui_pow_ui(scale.get_mpz_t(),10,24);
        Z margin=(scale*gap)/(u*u),error=(scale*sum)/u;
        cout<<"row "<<n<<" "<<k<<" "<<nz<<" "<<margin<<" "<<error<<" "<<mpz_sgn(gap.get_mpz_t())<<endl;
        left.swap(mid);mid.swap(right);lastE.swap(nextE);
    }
}
"""
(work/"pairs.cpp").write_text(src)
cmd = ["g++","-O3","-std=c++17",str(work/"pairs.cpp"),"-lgmpxx","-lgmp","-o",str(work/"pairs")]
p=subprocess.run(cmd,capture_output=True,text=True)
print("workspace",work,"compile",p.returncode,p.stderr[:3000],flush=True)
if not p.returncode:
    for args in [(6,2,3),(1024,64,64),(2048,91,91)]:
        t=time.monotonic()
        p=subprocess.run([str(work/"pairs"),*map(str,args)],capture_output=True,text=True,timeout=185)
        print(p.stdout,p.stderr,"exit",p.returncode,"seconds",round(time.monotonic()-t,2),flush=True)
```

```python
import subprocess, tempfile, time
from pathlib import Path
from fractions import Fraction

# Native MPFR rectangular intervals. Every real operation has directed endpoints.
src = r'''
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <chrono>
extern "C" {
struct V { long prec; int sign; long exp; mp_limb_t *limbs; };
using f = V[1];
void mpfr_init2(f,long); void mpfr_clear(f);
int mpfr_set(f,const f,int); int mpfr_set_si(f,long,int);
int mpfr_const_pi(f,int); int mpfr_cmp(const f,const f);
int mpfr_cmp_ui(const f,unsigned long);
#define BIN(op) int mpfr_##op(f,const f,const f,int)
BIN(add); BIN(sub); BIN(mul);
#define UN(op) int mpfr_##op(f,const f,int)
UN(neg); UN(sqrt); UN(exp); UN(cos); UN(sin);
int mpfr_mul_ui(f,const f,unsigned long,int);
int mpfr_div_ui(f,const f,unsigned long,int);
int mpfr_ui_div(f,unsigned long,const f,int);
int mpfr_mul_2ui(f,const f,unsigned long,int);
int mpfr_get_z(mpz_t,const f,int);
int mpfr_number_p(const f);
}
constexpr int DN=3, UP=2, P=5504, B=224;
int angle,step;
struct I {
    f l,h;
    I(long x=0,long y=0,bool pair=false) {
        mpfr_init2(l,P); mpfr_init2(h,P);
        mpfr_set_si(l,x,DN); mpfr_set_si(h,pair?y:x,UP);
    }
    I(const I& a):I(){*this=a;}
    I& operator=(const I& a){mpfr_set(l,a.l,DN);mpfr_set(h,a.h,UP);return *this;}
    ~I(){mpfr_clear(l);mpfr_clear(h);}
};
I operator+(const I&a,const I&b){I v;mpfr_add(v.l,a.l,b.l,DN);mpfr_add(v.h,a.h,b.h,UP);return v;}
I operator-(const I&a,const I&b){I v;mpfr_sub(v.l,a.l,b.h,DN);mpfr_sub(v.h,a.h,b.l,UP);return v;}
I operator-(const I&a){I v;mpfr_neg(v.l,a.h,DN);mpfr_neg(v.h,a.l,UP);return v;}
int sign(const I&a){return mpfr_cmp_ui(a.l,0)>=0?1:mpfr_cmp_ui(a.h,0)<=0?-1:0;}
I operator*(const I&a,const I&b){
    I v; int x=sign(a),y=sign(b);
    const V *al,*bl,*ah,*bh;
    if(x>0){
        al=y<0?a.h:(y==0?a.h:a.l); bl=b.l;
        ah=y<0?a.l:a.h; bh=b.h;
    }else if(x<0){
        al=y<0?a.h:a.l; bl=b.h;
        ah=y>0?a.h:a.l; bh=b.l;
    }else if(y){
        al=y>0?a.l:a.h; bl=y>0?b.h:b.l;
        ah=y>0?a.h:a.l; bh=bl;
    }else{
        I w;
        mpfr_mul(v.l,a.l,b.h,DN);mpfr_mul(w.l,a.h,b.l,DN);
        if(mpfr_cmp(w.l,v.l)<0)mpfr_set(v.l,w.l,DN);
        mpfr_mul(v.h,a.l,b.l,UP);mpfr_mul(w.h,a.h,b.h,UP);
        if(mpfr_cmp(w.h,v.h)>0)mpfr_set(v.h,w.h,UP);
        return v;
    }
    mpfr_mul(v.l,al,bl,DN);mpfr_mul(v.h,ah,bh,UP);return v;
}
I mul(const I&a,unsigned long j){I v;mpfr_mul_ui(v.l,a.l,j,DN);mpfr_mul_ui(v.h,a.h,j,UP);return v;}
I divi(const I&a,unsigned long j){I v;mpfr_div_ui(v.l,a.l,j,DN);mpfr_div_ui(v.h,a.h,j,UP);return v;}
I inv(const I&a){
    if(mpfr_cmp_ui(a.l,0)<=0){std::fprintf(stderr,"unresolved divisor t=%d j=%d\n",angle,step);std::exit(2);}
    I v;mpfr_ui_div(v.l,1,a.h,DN);mpfr_ui_div(v.h,1,a.l,UP);return v;
}
struct C{
    I x,y;
    C(const I&a=I(),const I&b=I()):x(a),y(b){}
};
C operator+(const C&a,const C&b){return C(a.x+b.x,a.y+b.y);}
C operator-(const C&a,const C&b){return C(a.x-b.x,a.y-b.y);}
C operator*(const C&a,const C&b){return C(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x);}
C mul(const C&a,unsigned long j){return C(mul(a.x,j),mul(a.y,j));}
C divi(const C&a,unsigned long j){return C(divi(a.x,j),divi(a.y,j));}
C operator/(const C&a,const C&b){
    I d=inv(b.x*b.x+b.y*b.y);
    C u=a*C(b.x,-b.y);return C(u.x*d,u.y*d);
}
I trig(const I&a,bool cosine){
    I v,err;mpfr_sub(err.h,a.h,a.l,UP);
    auto fun=cosine?mpfr_cos:mpfr_sin;
    fun(v.l,a.l,DN);fun(v.h,a.l,UP);
    mpfr_sub(v.l,v.l,err.h,DN);mpfr_add(v.h,v.h,err.h,UP);return v;
}
int main(int argc,char**argv){
    int first=std::atoi(argv[1]),last=std::atoi(argv[2]),end=first-1;
    constexpr int n=262400,M=16384,T=3200;
    I pi,root,base,N(n),negN(-n);
    mpfr_const_pi(pi.l,DN);mpfr_const_pi(pi.h,UP);
    mpfr_sqrt(root.l,N.l,DN);mpfr_sqrt(root.h,N.h,UP);
    mpfr_exp(base.l,negN.l,DN);mpfr_exp(base.h,negN.h,UP);
    C one(I(1)),tail(I(0,2,true),I(-1,1,true));
    mpz_t lo[26],hi[26],tmp;mpz_init(tmp);
    for(int i=0;i<26;i++){mpz_init(lo[i]);mpz_init(hi[i]);}
    auto start=std::chrono::steady_clock::now();
    for(angle=first;angle<=last;angle++){
        I u=divi(mul(pi,angle),M);
        C s(root*trig(u,true),root*trig(u,false)),z=s*s;
        C is=divi(C(s.x,-s.y),n),a=tail,b=tail;
        for(int j=T;j>=1;j--){
            a=one+divi(z*a,j*j);b=one+divi(z*b,j*(j+1));
        }
        C old=one,r=(s*b)/a,R=a,F(base);
        I phase=divi(mul(pi,2*((n*angle)%M)),M);
        I c=trig(phase,true),d=trig(phase,false);
        for(step=1;step<=1040;step++){
            C G=F*R;
            if(step>=1015){
                C w=G-F;I v=mul(c*w.x+d*w.y,angle?2:1);
                if(!mpfr_number_p(v.l)||!mpfr_number_p(v.h)||mpfr_cmp(v.l,v.h)>0)return 3;
                mpfr_mul_2ui(v.l,v.l,B,DN);mpfr_mul_2ui(v.h,v.h,B,UP);
                mpfr_get_z(tmp,v.l,DN);mpz_add(lo[step-1015],lo[step-1015],tmp);
                mpfr_get_z(tmp,v.h,UP);mpz_add(hi[step-1015],hi[step-1015],tmp);
            }
            if(step<1040){
                C h=one-r*r,next=mul(r*is,step)/h-old;
                R=R*h;old=r;r=next;
            }
            F=G;
        }
        end=angle;
        if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>230)break;
    }
    std::printf("%d\n",end);
    for(int i=0;i<26;i++)gmp_printf("%Zd %Zd\n",lo[i],hi[i]);
}
'''
first, last = 0, 128
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"filter.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"filter.cpp"),
                    "-o",str(path/"filter"),"-l:libmpfr.so.6","-l:libgmp.so.10"],
                   check=True)
    t0 = time.monotonic()
    out = subprocess.check_output([str(path/"filter"),str(first),str(last)],
                                  text=True).splitlines()
end = int(out[0])
acc = [tuple(map(int,line.split())) for line in out[1:]]
assert len(acc)==26 and all(l<=h for l,h in acc)
print("angles",first,end,"seconds",round(time.monotonic()-t0,1),
      "max width in 2^-224 units",max(h-l for l,h in acc))
if end != 128:
    print("partial lower accumulators", [l for l,h in acc])
else:
    n,M,J,B = 262400,16384,128,224
    H=1<<B
    rho=Fraction(n,n+M//2)**(M//2)
    assert M*2*rho/(1-rho) < Fraction(1,2**215)
    u=Fraction(J+1,M)
    smin=Fraction(314,100)*u-(4*u)**3/6
    assert smin>0 and 10*n*smin**2/7>=229
    # In the common scaling p_k/C, the alias and omitted angles
    # together cost < 2^-215 + 2*M*2^-229 < 2^-213.
    E=H>>213
    a={k:(l-E,h+E) for k,(l,h) in enumerate(acc,1015)}
    assert all(0<l<=h for l,h in a.values())
    def ceildiv(x,y): return -((-x)//y)
    q={k:(H*a[k-1][0]*a[k+1][0]//a[k][1]**2,
          ceildiv(H*a[k-1][1]*a[k+1][1],a[k][0]**2))
       for k in range(1016,1040)}
    for j in range(11):
        print(j,[(l*10**12//H,ceildiv(h*10**12,H))
                 for l,h in (q[k] for k in range(1026,1030))])
        bad=[(k,l,h) for k,(l,h) in q.items() if not 0<=l<=h<H]
        if bad:
            print("stencil not certified for next step",bad)
            break
        q={k:(l*l*(H-q[k-1][1])*(H-q[k+1][1])//(H*(H-l)**2),
              ceildiv(h*h*(H-q[k-1][0])*(H-q[k+1][0]),H*(H-h)**2))
           for k,(l,h) in q.items() if k-1 in q and k+1 in q}
```

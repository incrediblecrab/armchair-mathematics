```python
import math
import pathlib
import shutil
import subprocess
import tempfile
import time

# Independent sparse extension of the completed V=32768 rectangle.
# For h=gcd(E,C), write E=h*e. The necessary modulus inequality is
# C*e*v^3 < 2*d*J^3*T*h. Enumerate this envelope by divisors h of C.
# Six prime masks are tabulated in pairs so that whole runs of v can
# be screened without computing gcds or constructing large squares.
src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using L=int64_t; using Z=__int128_t; using M=__uint128_t;
constexpr int ps[]={23,29,31,37,41,43,17,19,47,53,7,11,13,59,61,67,71,73,79,83,89,97,5,3};
constexpr int P=sizeof(ps)/sizeof(*ps);
constexpr M window=((M)1<<57)-1;
int pop(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
bool possible(M m,int j,int goal){
    if(pop(m)<goal)return false;
    for(int b=j;b<=56;b++)if(pop((m>>b)&window)>=goal)return true;
    return false;
}
L sqr(Z n){
    L t=(L)sqrtl((long double)n);
    while((Z)(t+1)*(t+1)<=n)++t;
    while((Z)t*t>n)--t;
    return t;
}
L cube(Z n){
    L t=(L)cbrtl((long double)n);
    while((Z)(t+1)*(t+1)*(t+1)<=n)++t;
    while((Z)t*t*t>n)--t;
    return t;
}
int inverse(int a,int m){int b=1;while(a*b%m!=1)++b;return b;}
struct Wheel{
    int p,r,w,ids;
    vector<uint16_t> tab;
    Wheel(int p,int r):p(p),r(r),w(p*r),ids((p+1)*(r+1)),tab(2*w*w){
        vector<int> ip(p),ir(r);
        for(int k=1;k<p;k++)ip[k]=inverse(k,p);
        for(int k=1;k<r;k++)ir[k]=inverse(k,r);
        for(int E=0;E<w;E++)for(int y=0;y<w;y++){
            int a=E%p==0?0:y%p?(E%p)*ip[y%p]%p:p;
            int b=E%r==0?0:y%r?(E%r)*ir[y%r]%r:r;
            tab[2*w*E+y]=tab[2*w*E+y+w]=a*(r+1)+b;
        }
    }
    const uint16_t* row(L E) const{return tab.data()+2*w*(E%w);}
};
int main(int argc,char**argv){
    L V=atoll(argv[1]),T=atoll(argv[2]);int goal=atoi(argv[3]);
    array<Wheel,3> wh={Wheel(ps[0],ps[1]),Wheel(ps[2],ps[3]),Wheel(ps[4],ps[5])};
    L envelope=0,survivors=0,winners=0;
    for(int j=2;j<=9;j++)for(int i=1;i<j;i++){
        int d=gcd(i,j),I=i/d,J=j/d,C=I*J*(J-I);
        array<array<M,100>,P> masks{};
        array<array<int,100>,P> inv{};
        for(int z=0;z<P;z++){
            int p=ps[z];bool qs[100]={};
            for(int x=0;x<p;x++)qs[x*x%p]=true;
            for(int x=1;x<p;x++)inv[z][x]=inverse(x,p);
            for(int r=0;r<=p;r++){
                L u=r==p?1:r,v=r==p?0:1;
                L X=i*v*v-j*u*u,D=j*u-i*v,A=(X%p)*(X%p),q=4*D*u*v*(v-u)%p;
                for(int k=j-56;k<=56;k++)
                    if(qs[((A+k*q)%p+p)%p])masks[z][r]|=(M)1<<(k+56);
            }
        }
        array<vector<M>,3> pm;
        int ji[3];
        for(int z=0;z<3;z++){
            const auto &w=wh[z];ji[z]=inverse(J,w.w);
            auto piece=[&](int k,int r){
                int p=ps[k];
                // y=v/J; r=E/y. Then u/v=(I*J+r)/J^2 modulo p.
                int ix=r==p?p:(I*J+r)*inv[k][J*J%p]%p;
                return masks[k][ix];
            };
            for(int a=0;a<=w.p;a++)for(int b=0;b<=w.r;b++)
                pm[z].push_back(piece(2*z,a)&piece(2*z+1,b));
        }
        int stride=wh[1].ids;
        vector<uint8_t> pass(wh[0].ids*stride);
        for(int a=0;a<wh[0].ids;a++)for(int b=0;b<stride;b++)
            pass[a*stride+b]=possible(pm[0][a]&pm[1][b],j,goal);
        for(int h=1;h<=C;h++)if(C%h==0){
            Z top=(Z)2*d*J*J*J*T*h-1;
            L emax=top/((Z)C*(V+1)*(V+1)*(V+1));
            for(L e=1;e<=emax;e++){
                if(gcd(e,(L)(C/h))!=1)continue;
                L E=h*e,vmax=cube(top/((Z)C*e));
                // F>0 iff v>E*(sqrt(I*J)+I)/(I*(J-I)).
                L vlo=max(V+1,(sqr((Z)I*J*E*E)+I*E)/(I*(J-I))+1);
                if(vlo>vmax)break;
                L v=vlo;
                while((I*v+E)%J)++v;
                if(v>vmax)continue;
                L left=(vmax-v)/J+1;envelope+=left;
                const uint16_t* row[3];int pos[3];
                for(int z=0;z<3;z++){
                    row[z]=wh[z].row(E);pos[z]=(v*ji[z])%wh[z].w;
                }
                while(left){
                    int len=min<L>(left,wh[0].w);
                    const auto *r0=row[0]+pos[0],*r1=row[1]+pos[1],*r2=row[2]+pos[2];
                    for(int t=0;t<len;t++){
                        int a=r0[t],b=r1[t];
                        if(!pass[a*stride+b])continue;
                        M m=pm[0][a]&pm[1][b]&pm[2][r2[t]];
                        if(pop(m)<goal)continue;
                        L vv=v+(L)J*t,u=(I*vv+E)/J;
                        for(int z=6;z<P;z++){
                            int p=ps[z],r=vv%p?(u%p)*inv[z][vv%p]%p:p;
                            m&=masks[z][r];
                            if(pop(m)<goal)break;
                        }
                        if(!possible(m,j,goal)||gcd(u,vv)!=1)continue;
                        L F=I*vv*vv-J*u*u,G=gcd(2*E,F);
                        if(F<=0||gcd(E,F)!=h)return 2;
                        Z B=(Z)4*E*u*vv*(vv-u);
                        if(B%((Z)G*G))return 3;
                        B/=((Z)G*G);
                        L scale=1;while(B*scale*scale%d)++scale;
                        Z q=B*scale*scale/d;
                        if(q>T)continue;
                        ++survivors;
                        L x=F/G*scale;
                        M exact=0;
                        for(int k=j-56;k<=56;k++){
                            Z n=(Z)x*x+k*q;if(n<0)continue;
                            L y=sqr(n);if((Z)y*y==n)exact|=(M)1<<(56+k);
                        }
                        if(exact&~m)return 4;
                        if(!possible(exact,j,goal))continue;
                        ++winners;
                        if(goal>=13){
                            for(int s=j-56;s<=0;s++)if(pop((exact>>(s+56))&window)>=goal){
                                cout<<"CANDIDATE i j u v s x q: "<<i<<" "<<j<<" "<<u<<" "<<vv
                                    <<" "<<s<<" "<<x<<" "<<(L)q<<" offsets:roots";
                                for(int k=0;k<57;k++)if((exact>>(56+s+k))&1)
                                    cout<<" "<<k<<":"<<sqr((Z)x*x+(s+k)*q);
                                cout<<endl;break;
                            }
                        }
                    }
                    left-=len;v+=(L)len*J;
                    for(int z=0;z<3;z++){pos[z]+=len;if(pos[z]>=wh[z].w)pos[z]-=wh[z].w;}
                }
            }
        }
    }
    cout<<"V T goal envelope admissible_modular_survivors qualifying_seeds: "
        <<V<<" "<<T<<" "<<goal<<" "<<envelope<<" "<<survivors<<" "<<winners<<endl;
}
'''
start = time.monotonic()
with tempfile.TemporaryDirectory() as tmp:
    path = pathlib.Path(tmp)
    (path/"s.cpp").write_text(src)
    exe = str(path/"s")
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(path/"s.cpp"), "-o", exe], check=True)

    audit = subprocess.check_output([exe,"32","10000","5"],text=True)
    stats = list(map(int,audit.split(": ")[1].split()))
    assert stats[-2:] == [31,31]  # independent rectangular isqrt audit, turn 6
    print("positive-control replication:",audit.strip(),flush=True)
    for T in (10**15,10**16,3*10**16,10**17):
        remaining = 282-(time.monotonic()-start)
        if remaining < 4:
            break
        t = time.monotonic()
        try:
            subprocess.run([exe,"32768",str(T),"13"],check=True,timeout=remaining)
        except subprocess.TimeoutExpired:
            print("unfinished modulus ceiling omitted:",T,flush=True)
            break
        print("completed in seconds:",round(time.monotonic()-t,2),flush=True)
```

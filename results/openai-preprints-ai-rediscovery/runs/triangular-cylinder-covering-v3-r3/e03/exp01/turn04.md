```python
import ctypes
import subprocess
import tempfile
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

source = r'''
#include <algorithm>
#include <cmath>
#include <vector>
struct V { double x,y,z; };
V operator+(V a,V b){return {a.x+b.x,a.y+b.y,a.z+b.z};}
V operator-(V a,V b){return {a.x-b.x,a.y-b.y,a.z-b.z};}
V operator*(double s,V a){return {s*a.x,s*a.y,s*a.z};}
double dot(V a,V b){return a.x*b.x+a.y*b.y+a.z*b.z;}
V cross(V a,V b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
double len(V a){return std::sqrt(dot(a,a));}
using Face=std::vector<V>;using Poly=std::vector<Face>;
Poly tet(){V o{0,0,0},a{1,0,0},b{0,1,0},c{0,0,1};return {{o,b,a},{o,c,b},{o,a,c},{a,b,c}};}
void clip(Poly& poly,V n,double off){
    Face cap;Poly p;
    for(auto &f:poly){
        Face g;V a=f.back();double da=off+dot(n,a);
        for(V b:f){
            double db=off+dot(n,b);
            if((da<0)!=(db<0)){
                V t=a+(da/(da-db))*(b-a);g.push_back(t);
                bool ok=true;for(V old:cap)if(len(old-t)<1e-13)ok=false;
                if(ok)cap.push_back(t);
            }
            if(db>=0)g.push_back(b);
            a=b;da=db;
        }
        if(g.size()>=3)p.push_back(g);
    }
    if(cap.size()>=3){
        V ctr{0,0,0};for(V x:cap)ctr=ctr+x;ctr=(1./cap.size())*ctr;
        V e=cap[0]-ctr,f=(1./len(n))*cross(n,e);
        std::sort(cap.begin(),cap.end(),[&](V a,V b){
            return std::atan2(dot(f,a-ctr),dot(e,a-ctr))<std::atan2(dot(f,b-ctr),dot(e,b-ctr));});
        p.push_back(cap);
    }
    poly.swap(p);
}
double vol6(Poly const& p){
    V ctr{0,0,0};int k=0;
    for(auto&f:p)for(V a:f){ctr=ctr+a;k++;}
    if(!k)return 0;
    ctr=(1./k)*ctr;double v=0;
    for(auto&f:p)for(unsigned j=1;j+1<f.size();j++)
        v+=std::abs(dot(f[0]-ctr,cross(f[j]-ctr,f[j+1]-ctr)));
    return v;
}
extern "C" double go(double*s,double*out){
    Poly p=tet();
    for(int j=0;j<2;j++){double*t=s+4*j;clip(p,V{t[1]-t[0],t[2]-t[0],t[3]-t[0]},t[0]);}
    double v=vol6(p);
    Poly o=p;clip(o,V{1,1,1},-.5);clip(o,V{-1,0,0},.5);
    clip(o,V{0,-1,0},.5);clip(o,V{0,0,-1},.5);
    double vo=vol6(o);
    std::vector<V>N;
    for(auto&f:p){
        V a{0,0,0};for(unsigned k=1;k+1<f.size();k++)a=a+cross(f[k]-f[0],f[k+1]-f[0]);
        if(len(a)>1e-22)N.push_back(a);
    }
    double best=1;V axis{0,0,0};
    for(unsigned j=0;j<N.size();j++)for(unsigned k=0;k<j;k++){
        V d=cross(N[j],N[k]);double l=len(d);
        if(l<=1e-12*len(N[j])*len(N[k]))continue;
        d=(1/l)*d;double b=-d.x-d.y-d.z;
        double den=std::abs(b)+std::abs(d.x)+std::abs(d.y)+std::abs(d.z);
        double num=0;for(auto a:N)num+=std::abs(dot(a,d));
        if(num/den<best){best=num/den;axis=d;}
    }
    if(v<1e-17)best=0;
    out[0]=best;out[1]=v;out[2]=vo;out[3]=axis.x;out[4]=axis.y;out[5]=axis.z;
    return best-(v+vo)/3;
}
'''
rng = np.random.default_rng(5351)
with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/'m.cpp').write_text(source)
    libpath=path/'m.so'
    subprocess.run(['c++','-O3','-shared','-fPIC','-std=c++14',str(path/'m.cpp'),'-o',str(libpath)],check=True)
    lib=ctypes.CDLL(str(libpath)); arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
    lib.go.argtypes=[arr,arr];lib.go.restype=ctypes.c_double
    out=np.empty(6)
    def val(x):
        return lib.go(x,out)
    worst=[]
    bins=[[1,None] for j in range(3)]
    for j in range(55000):
        x=rng.normal(size=8)
        f=val(x)
        if out[1]<.005 or out[1]>.98:continue
        axis=np.r_[-sum(out[3:]),out[3:]]
        k=np.count_nonzero(abs(axis)>1e-8)-2
        if f<bins[k][0]:bins[k]=[f,(x.copy(),out.copy())]
        if f<.10:worst.append((f,x))
    print("minimum cost minus 2*mu, grouped by support 2/3/4",bins)
    worst.sort(key=lambda t:t[0])
    def obj(x):
        f=val(x)
        return f+max(0.,.01-out[1])
    sols=[]
    for j in range(35):
        f,x=worst[j*4] if j<25 else worst[rng.integers(len(worst))]
        r=minimize(obj,x,method='Nelder-Mead',options=dict(maxiter=1200,xatol=2e-8,fatol=5e-12))
        sols.append((obj(r.x),r.x,out.copy()))
    sols.sort(key=lambda t:t[0])
    print("optimized",sols[:3])
```

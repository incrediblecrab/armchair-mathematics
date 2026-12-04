```python
import ctypes
import subprocess
import tempfile
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

# Optimize over triples of candidate axes, rather than only testing whether
# the three unconstrained minimizers happen to be independent. The shape
# relaxation uses |sum b_j T_j| <= diam(T) * sum |b_j| / 2.
source = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <vector>
struct V { double x,y,z; };
V operator+(V a,V b){ return {a.x+b.x,a.y+b.y,a.z+b.z}; }
V operator-(V a,V b){ return {a.x-b.x,a.y-b.y,a.z-b.z}; }
V operator*(double s,V a){ return {s*a.x,s*a.y,s*a.z}; }
double dot(V a,V b){ return a.x*b.x+a.y*b.y+a.z*b.z; }
V cross(V a,V b){ return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x}; }
double len(V a){return std::sqrt(dot(a,a));}
using Face=std::vector<V>;
using Poly=std::vector<Face>;
Poly tet(){V o{0,0,0},a{1,0,0},b{0,1,0},c{0,0,1};return {{o,b,a},{o,c,b},{o,a,c},{a,b,c}};}
void clip(Poly& poly,V n,double off){
    Face cap; Poly p;
    for(auto &f:poly){
        Face g; V a=f.back(); double da=off+dot(n,a);
        for(V b:f){
            double db=off+dot(n,b);
            if((da<0)!=(db<0)){
                V t=a+(da/(da-db))*(b-a); g.push_back(t);
                bool ok=true; for(V old:cap)if(len(old-t)<1e-13)ok=false;
                if(ok)cap.push_back(t);
            }
            if(db>=0)g.push_back(b);
            a=b; da=db;
        }
        if(g.size()>=3)p.push_back(g);
    }
    if(cap.size()>=3){
        V ctr{0,0,0}; for(V x:cap)ctr=ctr+x; ctr=(1./cap.size())*ctr;
        V e=cap[0]-ctr, f=(1./len(n))*cross(n,e);
        std::sort(cap.begin(),cap.end(),[&](V a,V b){
            return std::atan2(dot(f,a-ctr),dot(e,a-ctr))<std::atan2(dot(f,b-ctr),dot(e,b-ctr));});
        p.push_back(cap);
    }
    poly.swap(p);
}
struct Cand{V d,u; double cost;};
extern "C" double go(double *s,double angle,double minvol,double *out){
    double h[3];V n[3];std::vector<Cand>C[3]; double vpen=0;
    for(int i=0;i<3;i++){
        h[i]=s[4*i];n[i]={s[4*i+1]-h[i],s[4*i+2]-h[i],s[4*i+3]-h[i]};
    }
    for(int i=0;i<3;i++){
        Poly p=tet();for(int j=0;j<3;j++)if(i!=j)clip(p,n[i]-n[j],h[i]-h[j]);
        if(p.empty())return 9;
        V ctr{0,0,0};int count=0;for(auto&f:p)for(V a:f){ctr=ctr+a;count++;}
        ctr=(1./count)*ctr;
        std::vector<V>N;double v=0;
        for(auto&f:p){
            V a{0,0,0};for(unsigned k=1;k+1<f.size();k++)a=a+cross(f[k]-f[0],f[k+1]-f[0]);
            if(len(a)>1e-22)N.push_back(a);
            v+=std::abs(dot(a,f[0]-ctr));
        }
        out[15+i]=v;vpen+=3*std::max(0.,minvol-v);
        for(unsigned j=0;j<N.size();j++)for(unsigned k=0;k<j;k++){
            V d=cross(N[j],N[k]);double l=len(d);
            if(l<=1e-12*len(N[j])*len(N[k]))continue;
            d=(1/l)*d;double b=-d.x-d.y-d.z;
            double den=std::abs(b)+std::abs(d.x)+std::abs(d.y)+std::abs(d.z);
            double num=0;for(auto a:N)num+=std::abs(dot(a,d));
            V u{b+d.x-d.y-d.z,b-d.x+d.y-d.z,b-d.x-d.y+d.z};
            u=(1./len(u))*u;
            bool dup=false;for(auto c:C[i])if(len(cross(c.u,u))<1e-10)dup=true;
            if(!dup)C[i].push_back({d,u,num/den});
        }
        if(C[i].empty())return 9;
    }
    double best=1e10;
    for(auto a:C[0])for(auto b:C[1]){
        V ab=cross(a.u,b.u);
        for(auto c:C[2]){
            double det=std::abs(dot(ab,c.u)), cost=a.cost+b.cost+c.cost;
            double f=cost+vpen+.75*std::max(0.,angle-det);
            if(f<best){
                best=f;int j=0;for(auto x:{a,b,c}){
                    out[j++]=x.cost;out[j++]=x.d.x;out[j++]=x.d.y;out[j++]=x.d.z;
                }
                out[12]=det;out[13]=cost;out[14]=vpen;
            }
        }
    }
    return best;
}
'''
rng = np.random.default_rng(763453)
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"f.cpp").write_text(source)
    libpath = path/"f.so"
    subprocess.run(["c++","-O3","-shared","-fPIC","-std=c++14",str(path/"f.cpp"),"-o",str(libpath)],check=True)
    lib = ctypes.CDLL(str(libpath))
    arr = np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
    lib.go.argtypes = [arr,ctypes.c_double,ctypes.c_double,arr]
    lib.go.restype = ctypes.c_double
    out = np.empty(18)
    # First two scores are L and t*L+g, last is zero. This parametrizes
    # every max-of-three affine partition; biased seeds approach the sharp cut.
    def scores(x):
        return np.concatenate((x,np.zeros(4)))
    for angle, minvol in [(.25,.04),(.10,.015)]:
        def fun(x):
            return lib.go(scores(x),angle,minvol,out)
        pool = []
        for j in range(6000):
            if j%3:
                L=np.array([1.,1.,-1.,-1.])+rng.normal(size=4)*rng.uniform(.005,.6)
                x=np.r_[L,rng.uniform(.05,.95)*L+10**rng.uniform(-1.7,-.15)*rng.normal(size=4)]
            else:
                x=rng.normal(size=8)
            val=fun(x)
            if val<2:pool.append((val,x))
        pool.sort(key=lambda t:t[0])
        sols=[]
        for j in range(48):
            k=j*3 if j<24 else rng.integers(len(pool))
            r=minimize(fun,pool[k][1],method="Nelder-Mead",
                       options=dict(maxiter=1200,xatol=2e-8,fatol=5e-11))
            f=fun(r.x)
            sols.append((f,r.x.copy(),out.copy()))
        sols.sort(key=lambda t:t[0])
        print("det target",angle,"volume target",minvol,"sample best",pool[0][0])
        for f,x,y in sols[:3]:
            print("objective",f,"cost",y[13],"det",y[12],"volumes",y[15:],
                  "\nscores",np.round(x.reshape(2,4),8),"\ncost and axes",np.round(y[:12].reshape(3,4),8))
```

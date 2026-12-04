```python
import numpy as np, shutil, subprocess, tempfile, ctypes, os
from scipy.optimize import minimize
from pathlib import Path
wdir = Path(tempfile.mkdtemp(prefix="tetfan_"))
src = r'''
#include <cmath>
#include <algorithm>
#include <vector>
#include <array>
using std::vector;
struct V { double x,y,z; };
V operator+(V a,V b){ return {a.x+b.x,a.y+b.y,a.z+b.z}; }
V operator-(V a,V b){ return {a.x-b.x,a.y-b.y,a.z-b.z}; }
V operator*(double s,V a){return {s*a.x,s*a.y,s*a.z};}
double dot(V a,V b){return a.x*b.x+a.y*b.y+a.z*b.z;}
V cross(V a,V b){return {a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};}
using Face=vector<V>;
using Poly=vector<Face>;
Poly tet(){V o{0,0,0},a{1,0,0},b{0,1,0},c{0,0,1};return {{o,b,a},{o,c,b},{o,a,c},{a,b,c}};}
void clip(Poly& poly,V n,double off){
    Face cap;
    Poly p;
    for (auto &f:poly){
        Face g; V a=f.back(); double da=off+dot(n,a);
        for(V b:f){
            double db=off+dot(n,b);
            if((da<0)!=(db<0)){
                V pt=a+(da/(da-db))*(b-a);
                g.push_back(pt);
                bool ok=true; for(V old:cap)if(dot(old-pt,old-pt)<1e-26)ok=false;
                if(ok)cap.push_back(pt);
            }
            if(db>=0)g.push_back(b);
            a=b; da=db;
        }
        if(g.size()>=3)p.push_back(g);
    }
    if(cap.size()>=3){
        V ctr{0,0,0}; for(V x:cap) ctr=ctr+x;ctr=(1./cap.size())*ctr;
        V e=cap[0]-ctr, f=cross(n,e);
        f=(1/std::sqrt(dot(n,n)))*f;
        std::sort(cap.begin(),cap.end(),[&](V a,V b){
            return std::atan2(dot(f,a-ctr),dot(e,a-ctr))<std::atan2(dot(f,b-ctr),dot(e,b-ctr));});
        p.push_back(cap);
    }
    poly.swap(p);
}
extern "C" double fan(double *sc,double *T,int mode,double *res){
    V n[3]; double off[3];
    for(int i=0;i<3;i++){double *s=sc+4*i;off[i]=s[0]; n[i]={s[1]-s[0],s[2]-s[0],s[3]-s[0]};}
    double diam=0;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++){
        V q{T[3*i]-T[3*j],T[3*i+1]-T[3*j+1],T[3*i+2]-T[3*j+2]};
        diam=std::max(diam,std::sqrt(dot(q,q)));
    }
    double sum=0;
    for(int i=0;i<3;i++){
        Poly p=tet(); for(int j=0;j<3;j++)if(j!=i)clip(p,n[i]-n[j],off[i]-off[j]);
        vector<V> N;
        for(auto &f:p){V a{0,0,0};for(unsigned k=1;k+1<f.size();k++)a=a+cross(f[k]-f[0],f[k+1]-f[0]);
            if(dot(a,a)>1e-48)N.push_back(a);}
        double best=1e10;V ax{0,0,0};
        for(unsigned j=0;j<N.size();j++)for(unsigned k=0;k<j;k++){
            V d=cross(N[j],N[k]);double l=std::sqrt(dot(d,d));if(l<=1e-13*std::sqrt(dot(N[j],N[j])*dot(N[k],N[k])))continue;
            d=(1/l)*d;double b[4]={-d.x-d.y-d.z,d.x,d.y,d.z};
            double den=0;
            if(mode==0){for(double x:b)den+=std::abs(x);}
            else{V v{0,0,0};for(int m=0;m<4;m++)v=v+b[m]*V{T[3*m],T[3*m+1],T[3*m+2]};
                den=2*std::sqrt(dot(v,v))/diam;}
            if(den<=1e-14) continue;
            double num=0;for(V h:N)num+=std::abs(dot(h,d));
            if(num/den<best){best=num/den;ax=d;}
        }
        if(best==1e10)best=0;
        res[4*i]=best;res[4*i+1]=ax.x;res[4*i+2]=ax.y;res[4*i+3]=ax.z;sum+=best;
    }
    return sum;
}
'''
cpp = wdir/'fan.cpp'; so = wdir/'fan.so'
cpp.write_text(src)
subprocess.run([shutil.which("c++") or "g++","-O3","-shared","-fPIC","-std=c++14",str(cpp),"-o",str(so)],check=True)
fn=ctypes.CDLL(str(so)).fan
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
fn.argtypes=[arr,arr,ctypes.c_int,arr];fn.restype=ctypes.c_double
T=np.array([[1.,0,0],[-1.,0,0],[0,1.,1],[0,-1.,1]])
out=np.empty((3,4))
def F(s,mode=0,T=T):
    return fn(np.r_[s.reshape(2,4),np.zeros((1,4))],T,mode,out)
rng=np.random.default_rng(6147)
def fans():
    for k in range(6000):
        s=rng.normal(size=(2,4))
        if k%2:
            # Bisect on pair-sum, keeping a narrow third wedge between winners
            v=np.array([1.,1,-1,-1])
            s[0]=v+rng.normal(size=4)*rng.uniform(0,.35)
            s[1]=rng.uniform(.05,.95)*v+10**rng.uniform(-1.6,-.3)*rng.normal(size=4)
        yield s
pool=[]
for s in fans():
    f=F(s)
    if min(out[:,0])>.005:pool.append((f,s.flatten().copy()))
pool.sort(key=lambda t:t[0])
print("library",so,"active samples",len(pool),"best",pool[0])
sol=[]
for j in range(45):
    x=pool[j*3][1] if j<25 else pool[rng.integers(len(pool))][1]
    def objective(x):
        val=F(x)
        return val+10*max(0.,.004-min(out[:,0]))
    r=minimize(objective,x,method="Nelder-Mead",options=dict(maxiter=1200,xatol=2e-8,fatol=2e-10))
    sol.append((r.fun,r.x.copy()))
sol.sort(key=lambda t:t[0])
for f,x in sol[:4]:
    print("relative",f,np.round(x.reshape(2,4),7),"\n",out.copy() if False else (F(x),out.copy()),"physical",F(x,1))
np.savez(wdir/'start.npz',x=np.array([x for f,x in sol]),T=T)
```

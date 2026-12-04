```python
import ctypes, subprocess, numpy as np
from pathlib import Path
w=Path("/tmp/tetfan_p2fuxylc")
src=(w/"fan.cpp").read_text()
extra=r'''
double volume(Poly const& p){
    V ctr{0,0,0}; int count=0;
    for(auto &f:p)for(V a:f){ctr=ctr+a;count++;}
    if(!count)return 0;
    ctr=(1./count)*ctr;
    double v=0;
    for(auto &f:p)for(unsigned j=1;j+1<f.size();j++)
        v+=std::abs(dot(f[0]-ctr,cross(f[j]-ctr,f[j+1]-ctr)))/6;
    return v;
}
extern "C" void masses(double *sc,double *res){
    V n[3]; double off[3];
    for(int i=0;i<3;i++){double *s=sc+4*i;off[i]=s[0]; n[i]={s[1]-s[0],s[2]-s[0],s[3]-s[0]};}
    for(int i=0;i<3;i++){
        Poly p=tet(); for(int j=0;j<3;j++)if(j!=i)clip(p,n[i]-n[j],off[i]-off[j]);
        double v=volume(p);
        clip(p,V{1,1,1},-.5);clip(p,V{-1,0,0},.5);clip(p,V{0,-1,0},.5);clip(p,V{0,0,-1},.5);
        res[i]=v+volume(p);
    }
}
'''
(w/"mass.cpp").write_text(src+extra)
subprocess.run(["c++","-O3","-shared","-fPIC","-std=c++14",str(w/"mass.cpp"),"-o",str(w/"mass.so")],check=True)
lib=ctypes.CDLL(str(w/"mass.so"))
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
lib.fan.argtypes=[arr,arr,ctypes.c_int,arr];lib.fan.restype=ctypes.c_double
lib.masses.argtypes=[arr,arr];lib.masses.restype=None
out=np.empty((3,4));mass=np.empty(3);T=np.load(w/"start.npz")["T"]
def ev(x):
    s=np.r_[x.reshape(2,4),np.zeros((1,4))]
    lib.fan(s,T,0,out); lib.masses(s,mass)
    return out[:,0]-2*mass
rng=np.random.default_rng(5351)
worst=(1,None); excesses=[]; nonedge=0
for i in range(30000):
    x=rng.normal(size=8)
    d=ev(x)
    assert abs(sum(mass)-.25)<1e-10
    k=np.argmin(d)
    if d[k]<worst[0]:
        worst=(d[k],(x.copy(),d.copy(),mass.copy(),out.copy()))
    q=np.c_[-out[:,1:].sum(axis=1),out[:,1:]]
    active=(mass>.0001)&((np.abs(q)>1e-7).sum(axis=1)>2)
    if active.any():
        nonedge+=1;excesses.append(float(np.min(d[active])))
print("worst cell cost minus twice mass:",worst,"fans with active nonedges:",nonedge,"min nonedge:",min(excesses,default=None))
```

```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess, tempfile

@cache
def parts(n,m=14):
    if n==0:
        return ((),)
    return tuple((v,)+z for v in range(min(n,m),0,-1) for z in parts(n-v,v))
allp=sum((parts(n) for n in range(15)),())
idx={x:i for i,x in enumerate(allp)}

@cache
def dom(x,y):
    return all(sum(x[:r])>=sum(y[:r]) for r in range(1,len(y)+1))
@cache
def cells(x):
    return {(i,j):(v-1-j,sum(w>j for w in x[i+1:]))
            for i,v in enumerate(x) for j in range(v)}
@cache
def strips(x):
    out={}
    for s in product(*(range((x+(0,))[i+1],v+1) for i,v in enumerate(x))):
        z=tuple(v for v in s if v)
        if z!=x:
            out.setdefault(sum(x)-sum(z),[]).append(z)
    return out
@cache
def hook(x,k):
    return Counter(k*a+l+1 for a,l in cells(x).values())
@cache
def weights(x,z,k):
    xc,zc=cells(x),cells(z)
    new=xc.keys()-zc.keys()
    rows,cols={i for i,j in new},{j for i,j in new}
    f=hook(x,k).copy()
    f.subtract(hook(z,k))
    for i,j in zc:
        if i not in rows or j in cols:
            continue
        for sh,s in ((zc,1),(xc,-1)):
            a,l=sh[i,j]
            f[k*a+l+1]+=s
            f[k*(a+1)+l]-=s
    mx,mz=Counter(x),Counter(z)
    hl=[v for j,v in mz.items() if v==mx[j]+1]
    return f,hl

def put(f,*values):
    print(*values,file=f)
def writeplan(f,k):
    put(f,len(allp))
    for n in range(1,15):
        for x in reversed(parts(n)):
            ys=[y for y in parts(n) if dom(x,y)]
            put(f,n,idx[x],len(ys))
            for y in ys:
                u=y[1:]
                zs=[z for z in strips(x)[y[0]] if dom(z,u)]
                den=Counter()
                for z in zs:
                    den |= -weights(x,z,k)[0]
                ds=list(den.elements())
                put(f,idx[y],idx[u],len(zs),len(ds),*ds)
                for z in zs:
                    g,hl=weights(x,z,k)
                    gs=list((g+den).elements())
                    put(f,idx[z],len(gs),*gs,len(hl),*hl)

cpp=r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using Z=__int128_t;
using V=vector<Z>;
Z add(Z a,Z b){Z c;if(__builtin_add_overflow(a,b,&c))throw runtime_error("add overflow");return c;}
Z sub(Z a,Z b){Z c;if(__builtin_sub_overflow(a,b,&c))throw runtime_error("sub overflow");return c;}
Z mul(Z a,Z b){Z c;if(__builtin_mul_overflow(a,b,&c))throw runtime_error("mul overflow");return c;}
int get(){int v;cin>>v;if(!cin)throw runtime_error("input");return v;}
void trim(V &v){while(v.size()&&!v.back())v.pop_back();}
void bin(V &v,int h){
    if(!v.size())return;
    int L=v.size();v.resize(L+h);
    for(int i=L-1;i>=0;i--)v[i+h]=sub(v[i+h],v[i]);
}
void quot(V &v,int h){
    if(v.empty())return;
    int L=int(v.size())-h;
    if(L<1)throw runtime_error("degree");
    for(int i=0;i<L;i++)v[i+h]=add(v[i+h],v[i]);
    for(int i=L;i<int(v.size());i++)if(v[i])throw runtime_error("remainder");
    v.resize(L);
}
void accum(V &v,const V &w){
    v.resize(max(v.size(),w.size()));
    for(unsigned i=0;i<w.size();i++)v[i]=add(v[i],w[i]);
}
void subtractprod(V &u,const V &v,const V &w){
    if(v.empty()||w.empty())return;
    u.resize(max(u.size(),v.size()+w.size()-1));
    for(unsigned j=0;j<w.size();j++)if(w[j])
        for(unsigned i=0;i<v.size();i++)u[i+j]=sub(u[i+j],mul(v[i],w[j]));
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int N=get();
    vector<map<int,V>> J(N),H(N);
    J[0][0]=H[0][0]=V{1};
    for(int row=1;row<N;row++){
        int n=get(),x=get(),m=get();
        vector<int> ys;
        for(int p=0;p<m;p++){
            int y=get(),u=get(),len=get(),nd=get();ys.push_back(y);
            vector<int> den(nd);for(auto& b:den)b=get();
            V j,h;
            for(int t=0;t<len;t++){
                int z=get();V s=J.at(z).at(u),v=H.at(z).at(u);
                for(int l=get();l;l--)bin(s,get());
                for(int l=get();l;l--)bin(v,get());
                accum(j,s);accum(h,v);
            }
            trim(j);trim(h);for(int b:den)quot(j,b);
            J[x][y]=move(j);H[x][y]=move(h);
        }
        if(n<13)continue;
        auto rem=J[x];
        for(int y:ys){
            V& v=rem.at(y);trim(v);
            for(const auto &[z,h]:H.at(y))if(z!=y)subtractprod(rem.at(z),v,h);
            for(int d=0;d<n;d++)quot(v,1);
            cout<<x<<" "<<y<<" "<<v.size();
            for(auto a:v){
                if(a<INT64_MIN || a>INT64_MAX)throw runtime_error("output bound");
                cout<<" "<<(int64_t)a;
            }
            cout<<"\n";
        }
    }
}
'''
def mult(v,w):
    r=[0]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w):
            r[i+j]+=a*b
    return r
gramhash={2:"990fea64c13cde86b9615f807b99459a83c4bbbbe2cfc46c9c705156803df4e5",
          3:"045e159449915ff7ba2c3dba2cb1c97af240c1db57946e7e19179643aa03462e"}
with tempfile.TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve()
    (w/"check.cpp").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(w/"check.cpp"),"-o",str(w/"check")],check=True)
    for k in (2,3):
        with (w/"input").open("w") as f:
            writeplan(f,k)
        with (w/"input").open() as f, (w/"output").open("w") as out:
            subprocess.run([str(w/"check")],stdin=f,stdout=out,check=True)
        M={}
        with (w/"output").open() as f:
            for line in f:
                x,y,L,*v=map(int,line.split())
                assert L==len(v) and L and v[-1]
                M[allp[x],allp[y]]=v
        for n in (13,14):
            digest=sha256()
            positives=0
            for x in sorted(parts(n)):
                for y in sorted(parts(n)):
                    v=M.get((x,y),[])
                    positives+=sum(c>0 for c in v)
                    digest.update(len(v).to_bytes(2,"little"))
                    digest.update(b"".join(c.to_bytes(16,"little",signed=True) for c in v))
            if n==14:
                assert digest.hexdigest()==gramhash[k]
            else:
                assert positives=={2:320846,3:416148}[k]
            print(n,k,"positive coefficients",positives,"digest",digest.hexdigest())
        # Both factors below the rectangle are the off-diagonal entry (2)->(1,1).
        x,y=(7,5,2),(6,6,1,1)
        test=[0]*(2*k)+[1,2,1]
        fac=[k*a+l+1 for (i,j),(a,l) in cells(x).items() if i<2 and j<5]
        for h in fac:
            test=mult(test,[1]*h)
        assert test==M[x,y]
        print("example",x,y,"k",k,"rectangle factors",fac,
              "support",(2*k,len(test)-1),"sum",sum(test),
              "central coefficient",test[(2*k+len(test)-1)//2])
```

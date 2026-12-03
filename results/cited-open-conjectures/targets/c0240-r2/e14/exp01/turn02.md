```python
from pathlib import Path
import hashlib, shutil, subprocess

w = Path("moment35-4n44c42w").resolve()
data = w / "survivors.txt"
assert hashlib.sha256(data.read_bytes()).hexdigest() == "274afa4c25f803b5a60ae153f9f839dfa5c7a26452acbe9edc0986c007c3c55b"
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
using namespace std;
using U=uint64_t;
const U F=(U(1)<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
U rot(U x,int s){return ((x<<s)&F)|(x>>(35-s));}
U hashkey(U x){x^=x>>23;x*=0x2127599bf4325c37ULL;return x^(x>>47);}

struct Weights{
    vector<U> keys;
    vector<int> wt, old, slot;
    Weights():slot(1024,-1){}
    void grow(){
        slot.assign(2*slot.size(),-1);
        for(int i=0;i<(int)keys.size();i++){
            unsigned s=hashkey(keys[i])&(slot.size()-1);
            while(slot[s]>=0)s=(s+1)&(slot.size()-1);
            slot[s]=i;
        }
    }
    int get(U x){
        if(2*keys.size()>=slot.size())grow();
        unsigned s=hashkey(x)&(slot.size()-1);
        while(slot[s]>=0){
            if(keys[slot[s]]==x)return slot[s];
            s=(s+1)&(slot.size()-1);
        }
        int i=keys.size();slot[s]=i;keys.push_back(x);wt.push_back(0);
        return i;
    }
    void addpoint(U W){
        old=wt;
        for(int i=0;i<(int)old.size();i++){
            U z=keys[i]&W;
            int k=(z==keys[i]?i:get(z));
            wt[k]+=old[i];
        }
    }
};

U treecost(U A,const U *pair){
    int v[35],n=0;
    for(U q=A;q;q&=q-1)v[n++]=lo(q);
    U best[35]={},s=0;
    bool used[35]={};
    for(int k=0;k<n;k++){
        int i=-1;
        for(int j=0;j<n;j++)if(!used[j]&&(i<0||best[j]>best[i]))i=j;
        used[i]=true;s+=best[i];
        for(int j=0;j<n;j++)if(!used[j]){
            int d=(35+v[j]-v[i])%35;
            best[j]=max(best[j],pair[d]);
        }
    }
    return s;
}

int main(int argc,char**argv){
    assert(argc==4);
    ifstream f(argv[1]);ofstream out(argv[2]);
    assert(f&&out);
    int target=atoi(argv[3]),ct=0,dct=0,tct=0,dm=0,tm=0,maxkeys=0;
    U anchorct=0,B,N1,N2;int R;
    while(f>>B>>N1>>N2>>R){
        if(pc(B)!=target)continue;
        ++ct;
        U C=F^B,star=U(1)<<pc(C),sing[35]={};
        for(int t=0;t<35;t++)for(U q=rot(C,t);q;q&=q-1)sing[lo(q)]|=U(1)<<t;
        Weights W;W.get(F);W.wt[0]=1;
        for(U q=C;q;q&=q-1)W.addpoint(sing[lo(q)]);
        maxkeys=max(maxkeys,(int)W.keys.size());
        U pair[37][35]={},s0=0,s1=0,s2=0;
        for(int i=0;i<(int)W.keys.size();i++){
            U M=W.keys[i],v=W.wt[i];int h=pc(M);
            assert(M&1);
            s0+=v;s1+=v*(h-1);s2+=v*((h-1)*(h-2)/2);
            for(U q=M;q;q&=q-1)pair[h][lo(q)]+=v;
        }
        assert(s0==star&&s1==N1&&s2==N2);
        for(int r=34;r>=1;r--)for(int t=0;t<35;t++)pair[r][t]+=pair[r+1][t];
        U possible=0,treers=0;
        for(int r=3;r<=R;r++)if(r*pair[r][0]>star)possible|=U(1)<<r;
        if(!possible)continue;
        dct++;dm+=pc(possible);
        for(int i=0;i<(int)W.keys.size();i++){
            U A=W.keys[i];int r=pc(A);
            if(!(possible>>r&1))continue;
            bool canon=true;
            for(U q=A&(A-1);q;q&=q-1)
                if(rot(A,35-lo(q))<A){canon=false;break;}
            if(!canon)continue;
            U upper=r*pair[r][0]-treecost(A,pair[r]);
            if(upper>star){treers|=U(1)<<r;++anchorct;}
        }
        if(treers){
            tct++;tm+=pc(treers);
            out<<B<<' '<<N1<<' '<<N2<<' '<<R<<' '<<treers<<'\n';
        }
    }
    out.close();assert(out);
    printf("%d %d %d %d %d %d %llu %d\n",target,ct,dct,tct,dm,tm,
           (unsigned long long)anchorct,maxkeys);
}
'''
cc = next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
exe = w / "anchored"
subprocess.run([cc,"-std=c++17","-O3","-march=native","-x","c++","-","-o",str(exe)],
               input=src,text=True,check=True)
print("b input exact-rD-pass tree-pass rD-(B,r) tree-(B,r) tree-anchor-orbits max-local-masks",flush=True)
for b in range(25,7,-1):
    out=w/f"tree-{b}.txt"
    p=subprocess.run([str(exe),str(data),str(out),str(b)],capture_output=True,text=True,check=True)
    print(p.stdout.strip(),flush=True)
```

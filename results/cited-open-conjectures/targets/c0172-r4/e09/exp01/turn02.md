```python
from pathlib import Path
import tempfile, subprocess, shutil, importlib.util
base = Path.cwd()
work = Path(tempfile.mkdtemp(prefix="ucomp-", dir=base))
print("work", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;
struct T {
    int n=0;
    unsigned char d[20]{}, r[20][20]{};
    int pos(int a,int b) const {
        for(int i=0;i<d[a];++i) if(r[a][i]==b) return i;
        abort();
    }
    void insert(int a,int i,int b) {
        memmove(r[a]+i+1,r[a]+i,d[a]-i); r[a][i]=b; ++d[a];
    }
    T split(int v,int i,int j) const {
        T t=*this;
        int k=d[v], z=t.n++, a=r[v][i], b=r[v][j];
        t.insert(a,pos(a,v)+1,z); t.insert(b,pos(b,v),z);
        for(int l=(j+1)%k;l!=i;l=(l+1)%k){
            int w=r[v][l]; t.r[w][pos(w,v)]=z;
        }
        t.d[v]=0; t.d[z]=0;
        for(int l=i;l<=j;++l) t.r[v][t.d[v]++]=r[v][l];
        t.r[v][t.d[v]++]=z;
        for(int l=j;;l=(l+1)%k) {
            t.r[z][t.d[z]++]=r[v][l]; if(l==i)break;
        }
        t.r[z][t.d[z]++]=v;
        return t;
    }
    void check() const {
        int edges2=0;
        for(int a=0;a<n;++a){
            assert(d[a]>=4); edges2+=d[a];
            int mask=0;
            for(int i=0;i<d[a];++i){
                int b=r[a][i],c=r[a][(i+1)%d[a]];
                assert(b<n && b!=a && !(mask>>b&1)); mask|=1<<b;
                assert(r[b][(pos(b,c)+1)%d[b]]==a);
            }
            for(int i=0;i<d[a];++i){
                int b=r[a][i], cnt=0;
                for(int j=0;j<d[b];++j)cnt+=(mask>>r[b][j])&1;
                assert(cnt==2);
            }
        }
        assert(edges2==6*n-12);
    }
    // A directed edge plus a choice of handedness roots the embedding.
    // BFS numbers new vertices in cyclic order, starting at their parent.
    string canon() const {
        unsigned char best[150],tmp[150]; int len=7*n-12;
        memset(best,255,len);
        int maxd=*max_element(d,d+n), bestkey=-1;
        for(int a=0;a<n;++a)if(d[a]==maxd)
          for(int i=0;i<d[a];++i) for(int s:{1,-1}){
            int b=r[a][i], k=d[a],
                c=r[a][(i+s+k)%k], h=r[a][(i-s+k)%k];
            int key=(d[b]*32+d[c])*32+d[h];
            if(key<bestkey)continue;
            if(key>bestkey){bestkey=key;memset(best,255,len);}
            int lab[20],inv[20],start[20]; fill(lab,lab+n,-1);
            lab[a]=0;inv[0]=a;start[0]=i;
            int m=1,used=0,cmp=0;
            for(int x=0;x<m;++x){
                int v=inv[x],p=start[x],from=used;
                tmp[used++]=d[v];
                for(int t=0;t<d[v];++t){
                    int w=r[v][p];
                    if(lab[w]<0){
                        lab[w]=m;inv[m]=w;start[m++]=pos(w,v);
                    }
                    tmp[used++]=lab[w];
                    p+=s;if(p==d[v])p=0;else if(p<0)p=d[v]-1;
                }
                if(cmp==0)cmp=memcmp(tmp+from,best+from,used-from);
                if(cmp>0)break;
            }
            if(cmp<0){assert(used==len);memcpy(best,tmp,len);}
        }
        return string((char*)best,len);
    }
    static T unpack(const string& s,int n){
        T t;t.n=n;int p=0;
        for(int i=0;i<n;++i){
            t.d[i]=s[p++];memcpy(t.r[i],s.data()+p,t.d[i]);p+=t.d[i];
        }
        assert(p==(int)s.size()); return t;
    }
};
#ifndef SKIP_MAIN
int main(int argc,char**argv){
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    if(lo==6){
        T t;t.n=6;
        for(int i=0;i<4;++i){
            t.d[i]=4;t.r[i][0]=(i+1)%4;t.r[i][1]=4;
            t.r[i][2]=(i+3)%4;t.r[i][3]=5;
            t.r[4][i]=i;t.r[5][i]=3-i;
        }
        t.d[4]=t.d[5]=4;t.check();
        ofstream("p6",ios::binary)<<t.canon();
    }
    for(int n=lo;n<hi;++n){
        auto start=chrono::steady_clock::now();
        ifstream in("p"+to_string(n),ios::binary);assert(in);
        unordered_set<string> next;
        string row(7*n-12,0); long long parents=0,trials=0;
        while(in.read(row.data(),row.size())){
            auto t=T::unpack(row,n);t.check();++parents;
            for(int v=0;v<n;++v)for(int i=0;i<t.d[v];++i)
              for(int j=i+2;j<t.d[v];++j)if(t.d[v]-(j-i)>=2){
                next.insert(t.split(v,i,j).canon());++trials;
              }
        }
        assert(in.eof()&&in.gcount()==0);
        ofstream out("p"+to_string(n+1),ios::binary);
        for(auto& q:next)out.write(q.data(),q.size());
        out.close();assert(out.good());
        cerr<<n+1<<" parents="<<next.size()<<" from="<<parents
            <<" splits="<<trials<<" seconds="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
#endif
'''
(work/"gen.cc").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","gen.cc","-o","gen"],cwd=work,check=True)
subprocess.run(["./gen","6","16"],cwd=work,check=True,timeout=240)
print("SAT packages", {m:bool(importlib.util.find_spec(m))
                       for m in ("pysolvers","pynauty","igraph","z3")})
```

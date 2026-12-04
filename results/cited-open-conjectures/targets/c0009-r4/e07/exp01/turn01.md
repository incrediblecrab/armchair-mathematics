```python
import base64, itertools, os, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ramsey98_"))
print("work:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
using Part=vector<V>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int bit(int m){return __builtin_ctz((unsigned)m);}
int tr[120][32], em[120][1024], ed[5][5], unb[5], U, eu;
V autos, masks;
int B[8], A[9], baseD[13], E, target, opts[32], cost[32], inc[32], no;
int tailOr[33],tailAnd[33],tailMin[33],tailMax[33], adj[22];
long long profiles, leaves, qualified;
set<string> seen;

string canon(const Part &init,const V &w,const V &g){
    Part c=init;
    while(true){
        Part h;
        for(auto &cell:c){
            map<V,V> split;
            for(int x:cell){
                V sig;
                for(auto &cl:c){
                    int n=0; for(int y:cl)n+=g[x]>>y&1;
                    sig.push_back(n);
                }
                split[sig].push_back(x);
            }
            for(auto &kv:split)h.push_back(kv.second);
        }
        if(h.size()==c.size())break;
        c.swap(h);
    }
    int k=-1;
    for(int i=0;i<(int)c.size();++i)
        if(c[i].size()>1 && (k<0||c[i].size()<c[k].size()))k=i;
    if(k<0){
        string s(1,char(c.size()));
        for(auto &cl:c)s+=char(w[cl[0]]);
        for(int i=0;i<(int)c.size();++i)for(int j=0;j<i;++j)
            s+=char(g[c[i][0]]>>c[j][0]&1);
        return s;
    }
    string best;
    for(int x:c[k]){
        Part h=c; V cl=c[k]; cl.erase(find(cl.begin(),cl.end(),x));
        h[k]=V{x};h.insert(h.begin()+k+1,cl);
        string s=canon(h,w,g);
        if(best.empty()||s<best)best=s;
    }
    return best;
}
string nameGraph(){
    map<int,V> twins;
    for(int i=0;i<22;++i)twins[adj[i]].push_back(i);
    V r,w;map<int,V> sizes;
    for(auto &kv:twins){
        sizes[kv.second.size()].push_back(r.size());
        r.push_back(kv.second[0]);w.push_back(kv.second.size());
    }
    V g(r.size());Part c;
    for(auto &kv:sizes)c.push_back(kv.second);
    for(int i=0;i<(int)r.size();++i)for(int j=0;j<(int)r.size();++j)
        if(adj[r[i]]>>r[j]&1)g[i]|=1<<j;
    return canon(c,w,g);
}
bool ind(int m,int k){
    if(k==0)return true;
    while(pc(m)>=k){
        int i=bit(m);m&=m-1;
        if(ind(m&~adj[i],k-1))return true;
    }
    return false;
}
void edge(int i,int j){adj[i]|=1<<j;adj[j]|=1<<i;}
void test(){
    ++leaves;fill(adj,adj+22,0);
    for(int i=0;i<5;++i)for(int j=0;j<i;++j)if(unb[i]>>j&1)edge(i+17,j+17);
    for(int i=0;i<9;++i){
        for(int j=0;j<8;++j)if(!(A[i]&B[j]))edge(i,9+j);
        for(int j=0;j<5;++j)if(A[i]>>j&1)edge(i,17+j);
    }
    for(int i=0;i<8;++i)for(int j=0;j<5;++j)if(B[i]>>j&1)edge(9+i,17+j);
    int s=0,total=0;
    for(int i=0;i<22;++i){
        int d=pc(adj[i]);total+=d;
        if(d>9)return;
        if(d==9)s|=1<<i;
    }
    assert(total==2*E && pc(adj[0])==8 && pc(adj[9])==9);
    if(pc(s)<2*E-176||pc(s)>9)return;
    for(int i=0;i<22;++i){
        if((s>>i&1)&&(adj[i]&s))return;
        for(int j=0;j<i;++j){
            bool blue=adj[i]>>j&1, common=adj[i]&adj[j];
            if(blue==common)return;
        }
    }
    if(ind((1<<22)-1,10))return;
    ++qualified;
    if(seen.insert(nameGraph()).second){
        for(int i=0;i<22;++i)printf("%d%c",adj[i],i==21?'\n':' ');
        fflush(stdout);
    }
}
void rows(int used,int first,int left,const array<int,13>&deg){
    if(used==9){if(!left)test();return;}
    int n=9-used;
    if(first==no||n*tailMin[first]>left||n*tailMax[first]<left)return;
    int loss=0,smax=0,smin=0;
    for(int j=0;j<13;++j){
        int lo=deg[j]+n*(tailAnd[first]>>j&1);
        int hi=deg[j]+n*(tailOr[first]>>j&1);
        if(lo>9)return;
        loss+=max(0,8-hi);
        smax+=hi>=9;smin+=lo==9;
    }
    if(loss+target>185-2*E || smax<2*E-176+target+loss || smin>9)return;
    for(int t=first;t<no;++t){
        int c=cost[t];if(c>left)continue;
        if(n==1 && c!=left)continue;
        auto d=deg; bool ok=true;
        for(int m=inc[t];m;m&=m-1)if(++d[bit(m)]>9){ok=false;break;}
        if(!ok)continue;
        A[used]=opts[t];
        rows(used+1,t,left-c,d);
    }
}
void bprofile(int L){
    ++profiles;
    int hits[32]={},joined[32]={},bdis[32]={};
    for(int p:masks)for(int j=0;j<8;++j){
        if(p&B[j])++hits[p];else{joined[p]|=B[j];bdis[p]|=1<<j;}
    }
    for(int p:masks)if(hits[p]+1<pc(p))return;
    for(E=91;E<=92;++E){
        target=72+L+eu-E;
        if(target<0||target>185-2*E)continue;
        no=0;
        for(int p:masks){
            int d=hits[p]-pc(p);
            if(d<0||d>target)continue;
            int cover=p|joined[p];
            for(int m=p;m;m&=m-1)cover|=unb[bit(m)];
            if(cover!=31)continue;
            opts[no]=p;cost[no]=d;inc[no]=(p<<8)|bdis[p];++no;
        }
        if(!no || opts[0]!=0)continue;
        tailOr[no]=0;tailAnd[no]=8191;tailMin[no]=9;tailMax[no]=-1;
        for(int i=no-1;i>=0;--i){
            tailOr[i]=tailOr[i+1]|inc[i];tailAnd[i]=tailAnd[i+1]&inc[i];
            tailMin[i]=min(tailMin[i+1],cost[i]);tailMax[i]=max(tailMax[i+1],cost[i]);
        }
        if((tailOr[0]>>8)!=31)continue; // A plus an untouched outsider is independent.
        array<int,13>d{};
        for(int j=0;j<8;++j)d[j]=pc(B[j])+1; // y is the distinguished empty A-row.
        for(int j=0;j<5;++j)d[j+8]=pc(unb[j])+hits[1<<j];
        A[0]=0;rows(1,0,target,d);
    }
}
bool canonicalB(int n){
    int q[8];
    for(int a:autos)if(a){
        for(int i=0;i<n;++i)q[i]=tr[a][B[i]];
        sort(q,q+n);
        if(lexicographical_compare(q,q+n,B,B+n))return false;
    }
    return true;
}
void brows(int n,int start,int L){
    if(L+eu>22 || L+eu+(8-n)*pc(masks.back())<0)return;
    if(n==8){if(L+eu>=19 && canonicalB(n))bprofile(L);return;}
    int mx=0;for(int j=start;j<(int)masks.size();++j)mx=max(mx,pc(masks[j]));
    if(L+eu+(8-n)*mx<19)return;
    if(n>1&&!canonicalB(n))return;
    for(int j=start;j<(int)masks.size();++j){
        B[n]=masks[j];brows(n+1,j,L+pc(B[n]));
    }
}
int main(int argc,char**argv){
    int low=argc>1?atoi(argv[1]):0, high=argc>2?atoi(argv[2]):1023,ix=0;
    for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)ed[i][j]=ed[j][i]=ix++;
    V perm={0,1,2,3,4};ix=0;
    do{
        for(int m=0;m<32;++m)for(int i=0;i<5;++i)if(m>>i&1)tr[ix][m]|=1<<perm[i];
        for(int m=0;m<1024;++m)for(int i=0;i<5;++i)for(int j=0;j<i;++j)
            if(m>>ed[i][j]&1)em[ix][m]|=1<<ed[perm[i]][perm[j]];
        ++ix;
    }while(next_permutation(perm.begin(),perm.end()));
    for(U=low;U<=high;++U){
        autos.clear();bool ok=true;
        for(int a=0;a<120;++a){if(em[a][U]<U)ok=false;if(em[a][U]==U)autos.push_back(a);}
        if(!ok)continue;
        fill(unb,unb+5,0);
        for(int i=0;i<5;++i)for(int j=0;j<i;++j)if(U>>ed[i][j]&1){unb[i]|=1<<j;unb[j]|=1<<i;}
        for(int i=0;i<5;++i)for(int j=0;j<i;++j)if((unb[i]>>j&1)&&(unb[i]&unb[j]))ok=false;
        if(!ok)continue;
        masks.clear();for(int p=0;p<32;++p){
            bool good=true;for(int j=0;j<5;++j)if((p>>j&1)&&(unb[j]&p))good=false;
            if(good)masks.push_back(p);
        }
        profiles=leaves=qualified=0;eu=pc(U);B[0]=0;brows(1,0,0);
        fprintf(stderr,"U=%d B=%lld leaves=%lld qualifying=%lld cumulative_iso=%zu\n",
                U,profiles,leaves,qualified,seen.size());fflush(stderr);
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler is None:
    print("No C++ compiler; need a Python enumeration.")
else:
    exe = str(work / "enum")
    cp = subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                        input=src, text=True, capture_output=True)
    if cp.returncode:
        print(cp.stderr)
    else:
        t = time.monotonic()
        out = work / "graphs"
        with out.open("w") as f, (work/"stats").open("w") as log:
            try:
                status = subprocess.run([exe], stdout=f, stderr=log, timeout=250).returncode
            except subprocess.TimeoutExpired:
                status = "time limit (partial)"
        print("status:", status, "seconds:", round(time.monotonic()-t, 2))
        print((work/"stats").read_text())
        data = bytearray()
        for line in out.read_text().splitlines():
            g = list(map(int,line.split()))
            m = sum(((g[j] >> i) & 1) << k for k,(i,j) in
                    enumerate(itertools.combinations(range(22),2)))
            data.extend(m.to_bytes(29,"little"))
        packed = base64.b85encode(zlib.compress(data,9)).decode()
        print("representatives:",len(data)//29)
        if len(packed)<14000:
            print("packed:", packed)
```

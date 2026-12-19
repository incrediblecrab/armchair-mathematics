```python
from pathlib import Path
import subprocess, shutil, json, time, gzip

w = Path("/home/runner/work/_temp/w/cut312-valluy4k")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
constexpr int F=4095, N=34;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct Flow {
    int head[N],lev[N],it[N],balance[N]{},to[512],cap[512],nxt[512],ne=0;
    Flow(){fill(head,head+N,-1);}
    void add(int u,int v,int c){
        assert(c>=0 && ne+2<=512);
        to[ne]=v;cap[ne]=c;nxt[ne]=head[u];head[u]=ne++;
        to[ne]=u;cap[ne]=0;nxt[ne]=head[v];head[v]=ne++;
    }
    void bound(int u,int v,int lo,int hi){
        assert(lo<=hi); balance[u]-=lo;balance[v]+=lo;
        if(hi>lo)add(u,v,hi-lo);
    }
    bool bfs(){
        fill(lev,lev+N,-1);int q[N]={32},n=1;lev[32]=0;
        for(int i=0;i<n;i++)for(int e=head[q[i]];e>=0;e=nxt[e])
            if(cap[e] && lev[to[e]]<0){lev[to[e]]=1+lev[q[i]];q[n++]=to[e];}
        return lev[33]>=0;
    }
    int push(int u,int f){
        if(u==33)return f;
        for(int &e=it[u];e>=0;e=nxt[e])if(cap[e] && lev[to[e]]==lev[u]+1){
            int d=push(to[e],min(f,cap[e]));
            if(d){cap[e]-=d;cap[e^1]+=d;return d;}
        }
        return 0;
    }
    bool feasible(){
        int want=0;
        for(int u=0;u<32;u++)if(balance[u]>0){add(32,u,balance[u]);want+=balance[u];}
        else if(balance[u]<0)add(u,33,-balance[u]);
        while(want && bfs()){
            copy(head,head+N,it);
            while(int d=push(32,want)){want-=d;if(!want)return true;}
        }
        return want==0;
    }
};
struct Cut{int x,y;};
int p,q,r,l,P,Q,R,ho[12],hi_[12],fr[12],br[12],ac[12];
int mnB[4096],mnA[4096],un[4096],dup_[4096],px[4096],qy[4096];
vector<Cut> cuts[4096];
long long tested=0,kept=0;
bool exact(int u,int v,int x,int y){
    ++tested;
    int S=F^x^y, ex=x^(1<<u), ey=y^(1<<v);
    int inGate[12]{},outGate[12]{},i=0;
    Flow f;
    for(int z=S;z;z&=z-1,++i){
        int s=ix(z);
        if(!(hi_[s]&ex)){inGate[s]=28+i;f.bound(28+i,16+s,1,11);}
        if(!(ho[s]&ey)){outGate[s]=30+i;f.bound(4+s,30+i,1,11);}
    }
    f.bound(1,0,3*p+3*q-l,3*p+3*q-l);
    f.bound(0,2,3*q-l,3*q-l);f.bound(3,1,3*p-l,3*p-l);
    for(int a=0;a<12;a++){
        int bit=1<<a;
        if(bit&P)f.bound(0,4+a,3,3);else f.bound(2,4+a,br[a],q);
        if(bit&Q)f.bound(16+a,1,3,3);else f.bound(16+a,3,ac[a],p);
        int allowed=fr[a] & ((bit&x)?F^y:F);
        for(int z=allowed;z;z&=z-1){
            int b=ix(z);
            int i=(outGate[a] && ((1<<b)&ey))?outGate[a]:4+a;
            int j=(inGate[b] && (bit&ex))?inGate[b]:16+b;
            f.add(i,j,1);
        }
    }
    return f.feasible();
}
int main(int argc,char**argv){
    r=atoi(argv[1]);p=atoi(argv[2]);q=atoi(argv[3]);l=atoi(argv[4]);
    P=(1<<p)-1;Q=((1<<q)-1)<<p;R=F^P^Q;
    assert(pc(R)==r);
    for(int x=0;x<=F;x++){
        px[x]=pc(x&P);qy[x]=pc(x&Q);
        if(pc(x)<2 || pc(x)>8)continue;
        int rest=F^x;
        for(int a=rest;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
            cuts[x].push_back({x,rest^(a&-a)^(b&-b)});
    }
    int idx=0;
    while(cin>>ho[p]){
        for(int i=p+1;i<12;i++)cin>>ho[i];
        fill(hi_,hi_+12,0);
        vector<pair<int,int>> edges;int eno[12][12];
        int maxin[12]{},maxout[12]{};
        for(int a=0;a<12;a++){
            fr[a]=((P&(1<<a))?F:Q)&~(1<<a);
            maxout[a]=fr[a]|ho[a];
            for(int z=ho[a];z;z&=z-1){int b=ix(z);hi_[b]|=1<<a;
                eno[a][b]=edges.size();edges.push_back({a,b});}
            for(int z=maxout[a];z;z&=z-1)maxin[ix(z)]|=1<<a;
        }
        int sa=3*p-l,sb=3*q-l;
        for(int i=0;i<12;i++){
            int b=1<<i;
            br[i]=(b&P)?0:max(0,4-pc(ho[i]));
            ac[i]=(b&Q)?0:max(0,4-pc(hi_[i]));
            sa-=ac[i];sb-=br[i];
        }
        vector<vector<Cut>> dom(edges.size());
        if(sa>=0 && sb>=0){
            for(int z=1;z<=F;z++){
                int i=ix(z),a=z&(z-1),b=1<<i;
                un[z]=un[a]|ho[i];dup_[z]=dup_[a]|(un[a]&ho[i]);
                mnB[z]=max(mnB[a],br[i]+int(bool(Q&b)));
                mnA[z]=max(mnA[a],ac[i]+int(bool(P&b)));
            }
            for(int x=1;x<F;x++){
                int dest=un[x]&~x;
                if(!dest || pc(dest)>3)continue;
                for(Cut c:cuts[x]){
                    int y=c.y,bh=dest&y;
                    if(!bh || (bh&(bh-1)) || (dup_[x]&bh))continue;
                    if(mnB[x]>q-qy[y] || mnA[y]>p-px[x])continue;
                    int lx=px[x]*max(0,4-p-r+pc(y&(P|R)));
                    int ly=qy[y]*max(0,4-q-r+pc(x&(Q|R)));
                    if(lx+ly>l)continue;
                    int v=ix(bh),ut=hi_[v]&x,u=ix(ut);
                    int s=F^x^y;bool ok=true;
                    for(int z=s;z;z&=z-1){
                        int i=ix(z);
                        if(!(maxin[i]&(x^ut)) || !(maxout[i]&(y^bh))){ok=false;break;}
                    }
                    if(!ok)continue;
                    // Upper bounds on P(X)->high and high->Q(Y), respectively.
                    int ax=sa,by=sb;
                    for(int z=(P|R)&~y;z;z&=z-1){
                        int i=ix(z);ax+=min(ac[i],px[x]-int(bool((z&-z)&x&P)));
                    }
                    for(int z=(Q|R)&~x;z;z&=z-1){
                        int i=ix(z);by+=min(br[i],qy[y]-int(bool((z&-z)&y&Q)));
                    }
                    if(max(lx,3*px[x]-ax)+max(ly,3*qy[y]-by)>l)continue;
                    dom[eno[u][v]].push_back(c);
                }
            }
        }
        vector<int> order(edges.size()),first(edges.size(),-1);
        iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int a,int b){return dom[a].size()<dom[b].size();});
        int bad=-1;
        for(int e:order){
            auto [u,v]=edges[e];
            for(int j=0;j<(int)dom[e].size();j++){
                Cut c=dom[e][j];if(exact(u,v,c.x,c.y)){first[e]=j;break;}
            }
            if(first[e]<0){bad=e;break;}
        }
        if(bad>=0){cout<<"- "<<edges[bad].first<<" "<<edges[bad].second<<"\n";}
        else{
            cout<<"+";
            for(int e=0;e<(int)edges.size();e++){
                auto [u,v]=edges[e];vector<int>d;
                for(int j=first[e];j<(int)dom[e].size();j++){
                    Cut c=dom[e][j];
                    if(j==first[e] || exact(u,v,c.x,c.y))d.push_back((c.x<<12)|c.y);
                }
                kept+=d.size();
                cout<<" "<<d.size();for(int n:d)cout<<" "<<n;
            }
            cout<<"\n";
        }
        ++idx;
    }
    cerr<<"forests="<<idx<<" flow_checks="<<tested<<" exact_cuts_retained="<<kept<<"\n";
}
'''
(w/"domain.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
subprocess.run([cc,"-std=c++17","-O3","-o",str(w/"domain"),str(w/"domain.cpp")],check=True)
driver = '''
from pathlib import Path
import gzip,json,subprocess,time,hashlib
def run_domain(w,profile):
    r,p,q,l,h=profile
    rows=[json.loads(line) for line in (w/f"{r}-{p}-{q}-{h}.jsonl").read_text().splitlines()]
    data="".join(" ".join(map(str,row))+"\\\\n" for row,wt in rows).encode()
    stem="-".join(map(str,profile))
    start=time.monotonic()
    out=w/(stem+".dom.gz")
    with gzip.open(out,"wb",compresslevel=2) as f:
        proc=subprocess.Popen([str(w/"domain"),*map(str,profile)],stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        result,err=proc.communicate(data)
        assert not proc.returncode,err
        f.write(result)
    lines=result.splitlines()
    assert len(lines)==len(rows)
    total=sum(line.startswith(b"+") for line in lines)
    assert all(line.startswith((b"+",b"- ")) for line in lines)
    print(stem,"survivors",total,"/",len(rows),err.decode().strip(),
          "sha256",hashlib.sha256(result).hexdigest(),"seconds",round(time.monotonic()-start,2),flush=True)
'''
(w/"driver.py").write_text(driver)
exec(driver)
profiles=json.loads((w/"profiles.json").read_text())
for profile in profiles[:-1]:
    run_domain(w,profile)
```

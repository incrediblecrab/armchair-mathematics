```python
from pathlib import Path
import tempfile, shutil, subprocess, json, time, sys
from collections import Counter

work = Path("/tmp/crt33-zw63r0xv")
sys.path.insert(0,str(work))
import engine as E

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using Z=uint64_t;
using I=uint32_t;
const Z M=(1ULL<<33)-1;
Z rot(Z x,int t){return ((x<<t)&M)|(x>>(33-t));}
int hi(I x){return 31-__builtin_clz(x);}
int add(I *p,I x){
    while(x){int k=hi(x); if(!p[k]){p[k]=x;return k;} x^=p[k];}
    return -1;
}
struct Search{
    Z B;
    int b,s,d,u,w,lo,order[11],mask[11],q3,no,nd;
    I piv[11][32]{},col[11][3]{};
    int nodes=0,limit=0;
    mt19937 gen;
    vector<Z> ans;
    int nv=0,ne=0,nt=0;
    Search(Z B_,int ss,int seed):B(B_),s(ss),gen(seed^(I)B_^(I)(B_>>32)){
        b=__builtin_popcountll(B);d=b+s;
        fill(mask,mask+11,0);
        for(int x=0;x<33;x++)if(B>>x&1)mask[x%11]|=1<<(x%3);
        q3=no=nd=0;
        for(int m:mask){int k=__builtin_popcount(m);q3+=k==3;no+=k!=0;nd+=max(0,k-1);}
        for(int i=0;i<11;i++)order[i]=i;
    }
    bool check(){
        vector<Z> g(d,0);
        I all[32]{};
        int r=0;
        for(int x=0;x<33;x++){
            I a=col[x%11][x%3];
            r+=add(all,a)>=0;
            while(a){int k=__builtin_ctz(a);g[k]|=1ULL<<x;a&=a-1;}
        }
        if(r!=d)return false;
        unordered_set<Z> D;
        for(int t=0;t<11;t++){
            I p[32]{};
            for(int x=0;x<33;x++)if(B>>x&1)
                add(p,col[(x%11+t)%11][x%3]);
            vector<Z> kers{0};
            for(int j=0;j<d;j++)if(!p[j]){
                I msg=1u<<j;
                for(int k=j+1;k<d;k++)if(__builtin_parity(p[k]&msg))msg^=1u<<k;
                Z v=0;
                for(I a=msg;a;a&=a-1)v^=g[__builtin_ctz(a)];
                if(!v)abort();
                int m=kers.size();
                for(int k=0;k<m;k++)kers.push_back(kers[k]^v);
            }
            if(kers.size()!=(1u<<s))return false;
            for(Z v:kers)if(v){D.insert(v);D.insert(rot(v,11));D.insert(rot(v,22));}
        }
        vector<Z> v(D.begin(),D.end());
        nv=v.size(); ne=nt=0;
        bool a[100][100]{};
        for(int i=0;i<nv;i++)for(int j=0;j<i;j++)if(D.count(v[i]^v[j])){
            if(s==1)return false;
            a[j][i]=true;ne++;
        }
        for(int i=0;i<nv;i++)for(int j=i+1;j<nv;j++)if(a[i][j])
            for(int k=j+1;k<nv;k++)if(a[i][k]&&a[j][k]){
                nt++;
                for(int l=k+1;l<nv;l++)if(a[i][l]&&a[j][l]&&a[k][l])return false;
            }
        ans=g;return true;
    }
    bool dfs(int depth){
        if(depth==11)return check();
        if(++nodes>limit)return false;
        int i=order[depth];
        int trials=depth<5?4:(depth<9?12:48);
        I start=gen(),step=gen()|1;
        trials=min(trials,1<<d);
        for(int tr=0;tr<trials&&nodes<=limit;tr++){
            I z=(start+step*tr)&((1u<<d)-1);
            I q=z&((1u<<u)-1), f=z>>u;
            if(!f || (q3&&!q))continue;
            I a0=f&lo,a1=(f>>1)&lo;
            I h=a1|((a0^a1)<<1);
            col[i][0]=q|(f<<u); col[i][1]=q|(h<<u); col[i][2]=q|((f^h)<<u);
            I *undo[34];int n=0;
            bool ok=true;
            for(int j=0;j<11&&ok;j++)if(mask[j]){
                I *p=piv[(i-j+11)%11];
                for(int m=mask[j];m;m&=m-1){
                    int k=add(p,col[i][__builtin_ctz(m)]);
                    if(k<0){ok=false;break;}
                    undo[n++]=p+k;
                }
            }
            if(ok&&dfs(depth+1))return true;
            while(n)*undo[--n]=0;
            if(depth==10 && ++nodes>limit)break;
        }
        return false;
    }
    bool run(int restarts,int budget){
        vector<int> ws;
        for(int j=1;j<=min(11,d/2);j++){
            int v=d-2*j;
            if(v>11||v<q3||2*j<nd||v>no+s)continue;
            if(s==1 && !v)continue;
            ws.push_back(j);
        }
        if(ws.empty())return false;
        shuffle(ws.begin(),ws.end(),gen);
        for(int e=0;e<restarts;e++){
            w=ws[e%ws.size()];u=d-2*w;lo=((1u<<(2*w))-1)/3;
            shuffle(order,order+11,gen);
            nodes=0;limit=budget;
            if(dfs(0))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 1;
    int ss=atoi(argv[1]),rr=atoi(argv[2]),budget=atoi(argv[3]),seed=atoi(argv[4]);
    int ms=atoi(argv[5]);Z B;
    while(cin>>B){
        for(int s=ss;s<=ms;s++){
            Search q(B,s,seed+s*881);
            if(q.run(rr,budget)){
                cout<<B<<" "<<s<<" "<<q.nv<<" "<<q.ne<<" "<<q.nt;
                for(Z v:q.ans)cout<<" "<<v;
                cout<<"\n";break;
            }
        }
    }
}
'''
(work/"invar.cpp").write_text(cpp)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
subprocess.run([cc,"-O3","-std=c++17",str(work/"invar.cpp"),"-o",str(work/"invar")],check=True)
pending = [int(x) for x in (work/"pending.jsonl").read_text().splitlines()]
start=time.monotonic()
newfile=work/"dfs1.txt"
found=set()
stats=Counter()
example={}
with newfile.open("w") as out:
    for b in range(5,10):
        group=[x for x in pending if x.bit_count()==b]
        for j in range(0,len(group),64):
            block=group[j:j+64]
            if time.monotonic()-start>235:
                break
            p=subprocess.run([str(work/"invar"),"0","5","38","330201","2"],
                             input="".join("%d\n"%x for x in block),text=True,
                             capture_output=True,check=True)
            out.write(p.stdout)
            stats[b,"tried"]+=len(block)
            for line in p.stdout.splitlines():
                B,s,n,e,t,*g=map(int,line.split())
                assert B in block and B not in found
                assert E.verify(B,g,s)==(n,e,t)
                found.add(B)
                stats[b,s]+=1
                example.setdefault(s,line)
        print("b, pending entering, tried, first successes by s=0/1/2, still pending:",
              b,len(group),stats[b,"tried"],*[stats[b,s] for s in range(3)],
              len(group)-sum(stats[b,s] for s in range(3)),flush=True)
        if time.monotonic()-start>235:
            break
(work/"pending2.txt").write_text("".join("%d\n"%B for B in pending if B not in found))
print("Examples: B s |D| edges triangles generators",example)
print("remaining",len(pending)-len(found),"elapsed",round(time.monotonic()-start,1))
```

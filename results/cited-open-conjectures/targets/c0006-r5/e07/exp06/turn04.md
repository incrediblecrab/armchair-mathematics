```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
from collections import Counter

# Reconstruct the one-residual-twin-class case. The two sides have
# masks 0 and 1; the cross rule gives [X,A0,A1,B0,B1] as below.
g = (20,24,9,6,3)
red = lambda a,b: (g[a] >> b) & 1
jobs = []
for n,l,E in [(27,12,136),(29,13,153),(30,13,171)]:
    aut = [p for p in it.permutations(range(5))
           if all(red(i,j)==red(p[i],p[j]) for i in range(5) for j in range(i))]
    classes=set()
    for cuts in it.combinations(range(1,n),4):
        z=(0,)+cuts+(n,)
        w=tuple(b-a for a,b in zip(z,z[1:]))
        if any(w[i]+w[j]>=l for i in range(5) for j in range(i) if not red(i,j)): continue
        if sum(w[i]*w[j]*red(i,j) for i in range(5) for j in range(i))<E: continue
        classes.add(min(tuple(w[i] for i in p) for p in aut))
    print("C5 profiles",n,sorted(classes),flush=True)
    jobs.extend((n,l,w) for w in sorted(classes))

# The 32-word actually omits digit 1. Adding red 04 and merging
# twins gives a five-cycle on {07},{2},{3},{5},{46} in this cyclic order.
cycle=(0,2,3,1,4)
trans={int(a):cycle[i] for i,s in enumerate(("07","2","3","5","46")) for a in s}
seed=tuple(trans[int(c)] for c in "37373737373764066666255225522525")
def count(s,l):
    ed=[(i,j) for j in range(len(s)) for i in range(j) if not red(s[i],s[j])]
    L=R={e:1 for e in ed}
    counts={2:len(ed)}
    for k in range(3,l+1):
        L,R=({(i,j):sum(R.get((h,j),0) for h in range(i+1,j)) for i,j in ed},
             {(i,j):sum(L.get((i,h),0) for h in range(i+1,j)) for i,j in ed})
        counts[k]=sum(L.values())
    tris=sum(red(s[i],s[j])*red(s[i],s[h])*red(s[j],s[h])
             for i,j,h in it.combinations(range(len(s)),3))
    return (len(s)*(len(s)-1)//2-len(ed),tris,counts[l-1],counts[l])
def longest(s):
    c=[1]*len(s); best=1
    for i in reversed(range(len(s))):
        row=1
        for j in range(i+1,len(s)):
            if not red(s[i],s[j]):
                row,c[j]=max(row,1+c[j]),max(c[j],1+row)
        best=max(best,row)
    return best
def sub(start,k,p):
    if not k:
        yield p+seed[start:];return
    for j in range(start,len(seed)-k+1):
        if j>start and seed[j-1]==seed[j]:continue
        yield from sub(j+1,k-1,p+seed[start:j])
wits={}
for n,l in [(27,12),(29,13),(30,13)]:
    weights={tuple(w[i] for i in p) for a,b,w in jobs if a==n for p in aut}
    hist=Counter()
    for s in sub(0,len(seed)-n,()):
        if tuple(s.count(i) for i in range(5)) not in weights:continue
        m=longest(s);hist[m]+=1
        if m<l and n not in wits:wits[n]=s
    print("saturated inherited orders",n,sorted(hist.items()),flush=True)
    if n in wits:
        print("WITNESS",n,"".join(map(str,wits[n])),count(wits[n],l),flush=True)

# Exact inward peeling, in row-processing order. Level 0 removes the
# innermost edge of each column if ell is odd, of each row if even;
# the LAST deletion always removes the innermost edge of each column.
# All earlier rows can be arbitrary: the suffix's token history is final.
src=r'''
#include <algorithm>
#include <cstdio>
#include <ctime>
#include <cstring>
#include <vector>
using namespace std;
int N,L,T,cm,rm,avail,adj[5]={20,24,9,6,3},w[5],word[32],K[10],nk;
int future[14],hs[14][4],nh[14],rowcap[32],colcap[32];
struct C {unsigned char q,good[14],need[14];};
struct S {unsigned short used[32]; C cl[10];} st[32];
long long nodes,cut[6]; double deadline;bool timeout;
int pop(int x){return __builtin_popcount((unsigned)x);}
bool inevitable(int pos,int rem,S &p){
    for(int opts=rem;opts;opts&=opts-1){
        int t=__builtin_ctz(opts),r=0;
        for(int j=pos+1;j<N;j++) if(!(adj[t]>>word[j]&1)){
            int a=avail&~(r|p.used[j]);
            if(!a)return true;
            r|=(a&-a)&rm;
        }
    }
    return false;
}
bool dfs(int m,int rem,int waste){
    if(m==N)return true;
    if((++nodes&65535)==0 && double(clock())/CLOCKS_PER_SEC>=deadline){
        timeout=true;return false;
    }
    int i=N-1-m; S &p=st[m],&s=st[m+1];
    // Try central twin classes less often only by symmetry, never by omission.
    for(int o=rem;o;o&=o-1){
        int t=__builtin_ctz(o),bit=1<<t,rr=w[t]==1?(rem^bit):rem;
        if(!m){
            bool same=false;
            for(int j=0;j<t;j++)if(w[j]==6 && w[t]==6 && N==30)same=true;
            if(same)continue;
        }
        int r=0, extra=0;
        bool ok=true;s.used[i]=0;word[i]=t;
        for(int j=i+1;j<N;j++){
            int u=p.used[j];s.used[j]=u;
            if(adj[t]>>word[j]&1)continue;
            int a=avail&~(u|r);
            if(!a){ok=false;break;}
            int f=a&-a;r|=f&rm;s.used[j]=u|(f&cm);
        }
        if(!ok){cut[0]++;continue;}
        int wa=waste+rowcap[i]-pop(r);
        if(wa>T){cut[1]++;continue;}
        --w[t];
        int deg[5]={};
        for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(!(adj[a]>>b&1))deg[a]+=w[b];
        for(int j=i;j<N;j++)extra+=max(0,colcap[j]-pop(s.used[j])-deg[word[j]]);
        if(wa+extra>T){++w[t];cut[2]++;continue;}
        for(int k=0;k<nk && ok;k++){
            C &z=s.cl[k];z=p.cl[k];int q=z.q;
            if(K[k]&bit){
                --z.q;
                for(int j=0;j<nh[q];j++){
                    int h=hs[q][j];z.good[h]|=adj[t];
                    if(!(future[q-1]>>h&1) && (z.need[h]&~z.good[h])){ok=false;break;}
                }
            }else if(!(z.good[q]&bit)){
                if(!(future[q]>>q&1)||!(rr&adj[t]&K[k]))ok=false;
                else z.need[q]|=bit;
            }
        }
        if(!ok){cut[3]++;}
        else if(m>=L-4 && inevitable(i-1,rr,s)){cut[4]++;}
        else if(dfs(m+1,rr,wa))return true;
        ++w[t];if(timeout)return false;
    }
    return false;
}
int main(){
    int sec;
    while(scanf("%d%d%d",&N,&L,&sec)==3){
        int e=0;nk=0;cm=rm=0;int D=L-1;
        for(int i=0;i<5;i++)scanf("%d",w+i);
        for(int i=0;i<5;i++)for(int j=0;j<i;j++){
            if(adj[i]>>j&1)e+=w[i]*w[j];
            else if(w[i]+w[j]==D)K[nk++]=(1<<i)|(1<<j);
        }
        T=e-(N-L+2)*(N-L+1)/2;
        for(int r=1;r<=L-2;r++)
            ((L-2-r)%2==0?cm:rm)|=1<<(r-1);
        avail=cm|rm;
        for(int j=0;j<N;j++){
            colcap[j]=pop(cm&((1u<<j)-1));
            rowcap[j]=pop(rm&((1u<<(N-1-j))-1));
        }
        memset(st,0,sizeof st);
        for(int k=0;k<nk;k++)st[0].cl[k].q=D;
        future[0]=0;
        for(int q=1;q<=D;q++){
            nh[q]=0;future[q]=future[q-1];
            for(int h=0;h<=D;h++){
                int sum=h+1+q+(q>h);
                if(sum==D+2||sum==D+3){hs[q][nh[q]++]=h;future[q]|=1<<h;}
            }
        }
        timeout=false;nodes=0;memset(cut,0,sizeof cut);
        deadline=double(clock())/CLOCKS_PER_SEC+sec;
        bool ok=dfs(0,31,0);
        printf("%d %s %lld",N,ok?"WITNESS":timeout?"PARTIAL":"EXCLUDED",nodes);
        for(int j=0;j<5;j++)printf(" %lld",cut[j]);
        if(ok){printf(" ");for(int j=0;j<N;j++)printf("%d",word[j]);}
        puts("");fflush(stdout);
    }
}'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp);(p/"ord.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-mpopcnt",str(p/"ord.cc"),"-o",str(p/"ord")],check=True)
    jbs=sorted((n,l,w) for n,l,w in jobs if n not in wits)
    inp="".join(" ".join(map(str,(n,l,130 if n==30 else 24,*w)))+"\n" for n,l,w in jbs)
    proc=subprocess.Popen([str(p/"ord")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write(inp);proc.stdin.close()
    for (n,l,w),line in zip(jbs,proc.stdout,strict=True):
        print(w,line.strip(),flush=True)
        if "WITNESS" in line:
            s=tuple(map(int,line.split()[-1]))
            assert longest(s)<l
            print("certificate (red edges,red triangles, blue AP_{ell-1},blue AP_ell)",count(s,l),flush=True)
    assert proc.wait()==0
```

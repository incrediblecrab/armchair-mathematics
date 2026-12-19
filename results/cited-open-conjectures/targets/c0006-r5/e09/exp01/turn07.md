```python
import itertools
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

# Replay the minimum-edge order exclusions, without assuming the earlier
# orbit counts. Use positive class weights and quotient Z/(3r-1), with red
# differences r through 2r-1. Test the 8- and 11-class quotients.
src = r"""
#include <algorithm>
#include <chrono>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int t,n,red[12],blue[12],w[12],rem[12],tail[12],word[31],rr[31],best[31];
int cc[31],rc[31],slack,full,deep,bc[2048],br[2048],past[31][2048];
vector<int> ss,zz,inS[12],inZ[12];
struct Q{int mask,u=0,seq[13]={},out[7]={};};
vector<Q> qs;
string fixedword;
long long nodes,cut[6];
Clock::time_point stopat;
int ct(unsigned x){return __builtin_ctz(x);}
int pc(unsigned x){return __builtin_popcount(x);}

int cliqueCut(int x,int support,int common,int live){
    for(auto &q:qs){
        if(!(q.mask&support) && !(q.mask&common))return 1;
        if(q.mask>>x&1){
            int h=q.u+1;
            // An outsider after k<=6 clique vertices needs a red neighbour
            // in clique ranks: {12} for k=0, {7} for k=6, and
            // {12-k,13-k} otherwise. Test when the last rank is assigned.
            if(h==7 && (q.out[6]&blue[x]))return 2;
            if(h==12 && (q.out[0]&blue[x]))return 2;
            if(h>=8 && (q.out[13-h]&blue[x]&blue[q.seq[h-1]]))return 2;
            if(h>=7){
                int guard=0;
                for(int j=1;j<=14-h;++j)guard|=red[h==j?x:q.seq[j]];
                if(live&~(guard|q.mask))return 2;
            }
        }else if(q.u>=7){
            int a=q.seq[13-q.u],b=q.seq[14-q.u];
            if((blue[x]>>a&1) && (blue[x]>>b&1))return 2;
        }
    }
    return 0;
}
bool visit(int p,int loss,int support,int common,int live){
    ++nodes;deep=max(deep,p);
    if((nodes&8191)==0 && Clock::now()>stopat)throw 1;
    if(p==n)return true;
    for(int opts=live;opts;opts&=opts-1){
        int x=ct(opts);
        if(p<(int)fixedword.size() && x!=fixedword[p]-'a')continue;
        int s=support|(1<<x),c=common&red[x],next=live;
        if(rem[x]==1)next^=1<<x;
        int why=cliqueCut(x,s,c,next);
        if(why){++cut[why-1];continue;}
        word[p]=x;best[p]=1;rr[p]=0;
        int nedit=0,edit[31],nchg=0,chg[31],old[31],col=0,mr=1;
        for(int i=p-1;i>=0;--i)if(blue[x]>>word[i]&1){
            int L=1+mr;mr=max(mr,1+best[i]);
            if(L>=13){why=3;break;}
            if(L>best[i]){
                chg[nchg]=i;old[nchg++]=best[i];best[i]=L;
            }
            // Assign this blue edge its earliest inside-out deletion slot.
            if(col<=rr[i])++col;
            else if(rr[i]==5){why=3;break;}
            else{edit[nedit++]=i;++rr[i];}
        }
        int newloss=loss+cc[p]-col;
        if(!why && newloss>slack)why=4;
        if(!why){
            int need=newloss;
            for(int i=0;i<=p;++i)
                need+=max(0,rc[i]-rr[i]-tail[word[i]]+((blue[x]>>word[i])&1));
            if(need>slack)why=5;
        }
        if(!why){
            // Wrap a known left-start path with k pairs from a blue
            // biclique, one vertex of each pair before and one after it.
            for(int z:inS[x])past[p][z]=bc[z];
            for(int j=0;j<=nchg && !why;++j){
                int i=j<nchg?chg[j]:p,k=(14-best[i])/2;
                for(int z:inS[word[i]])if(past[i][z]>=k && br[z]-((zz[z]>>x)&1)>=k){
                    why=6;break;
                }
            }
        }
        if(!why){
            int oldout[128];
            if(qs.size()>128)abort();
            for(size_t j=0;j<qs.size();++j){
                Q &q=qs[j];
                if(q.mask>>x&1)q.seq[++q.u]=x;
                else if(q.u<=6){oldout[j]=q.out[q.u];q.out[q.u]|=1<<x;}
            }
            --rem[x];
            for(int z:inS[x])++bc[z];
            for(int z:inZ[x])--br[z];
            for(int b=blue[x];b;b&=b-1)--tail[ct(b)];
            if(visit(p+1,newloss,s,c,next))return true;
            for(int b=blue[x];b;b&=b-1)++tail[ct(b)];
            for(int z:inZ[x])++br[z];
            for(int z:inS[x])--bc[z];
            ++rem[x];
            for(size_t j=0;j<qs.size();++j){
                Q &q=qs[j];
                if(q.mask>>x&1)--q.u;
                else if(q.u<=6)q.out[q.u]=oldout[j];
            }
        }else ++cut[why-1];
        while(nedit)--rr[edit[--nedit]];
        while(nchg){--nchg;best[chg[nchg]]=old[nchg];}
    }
    return false;
}
int main(int argc,char**argv){
    int ms=stoi(argv[1]);
    while(cin>>t){
        n=0;full=(1<<t)-1;
        for(int i=0;i<t;++i){cin>>w[i];rem[i]=w[i];n+=w[i];red[i]=0;inS[i].clear();inZ[i].clear();}
        string bits;cin>>bits>>fixedword;
        if(fixedword=="-")fixedword.clear();
        int E=0;
        for(int i=0;i<t;++i)for(int j=0;j<i;++j)if(bits[i*(i-1)/2+j]=='1'){
            red[i]|=1<<j;red[j]|=1<<i;E+=w[i]*w[j];
        }
        for(int i=0;i<t;++i){
            blue[i]=full^red[i];tail[i]=0;
            for(int b=blue[i];b;b&=b-1)tail[i]+=w[ct(b)];
        }
        qs.clear();ss.clear();zz.clear();
        for(int s=1;s<=full;++s){
            int z=full,wt=0;
            for(int b=s;b;b&=b-1){z&=blue[ct(b)];wt+=w[ct(b)];}
            if((s&z)==s){
                if(wt>12)abort();
                if(wt==12){Q q;q.mask=s;qs.push_back(q);}
            }
            if(!z)continue;
            int both=full;
            for(int b=z;b;b&=b-1)both&=blue[ct(b)];
            if(both!=s)continue;
            int ix=ss.size();ss.push_back(s);zz.push_back(z);bc[ix]=br[ix]=0;
            for(int b=s;b;b&=b-1)inS[ct(b)].push_back(ix);
            for(int b=z;b;b&=b-1){inZ[ct(b)].push_back(ix);br[ix]+=w[ct(b)];}
        }
        int slots=0;
        for(int p=0;p<n;++p){
            cc[p]=min(6,(p+1)/2);rc[p]=min(5,(n-1-p)/2);slots+=cc[p]+rc[p];
        }
        slack=slots-n*(n-1)/2+E;
        stopat=Clock::now()+chrono::milliseconds(ms);nodes=0;deep=0;fill(cut,cut+6,0);
        bool done=true,found=false;
        try{if(slack>=0)found=visit(0,0,0,full,full);}catch(int){done=false;}
        cout<<(found?"SAT":done?"UNSAT":"partial")<<" "<<nodes<<" "<<deep;
        for(auto v:cut)cout<<" "<<v;
        if(found){cout<<" ";for(int i=0;i<n;++i)cout<<char('a'+word[i]);}
        cout<<endl;
    }
}
"""

def candidates(r):
    t = 3*r-1
    bits = "".join(str(int(r<=i-j<=2*r-1)) for i in range(t) for j in range(i))
    def rec(w,left):
        if len(w)==t:
            if left:return
            ww=w+w
            if any(sum(ww[i:i+r])>12 for i in range(t)):return
            if any(w>v[i:]+v[:i] for v in (w,w[::-1]) for i in range(t)):return
            e=sum(w[i]*sum(ww[i+r:i+2*r]) for i in range(t))//2
            if e==171:yield w,bits
            return
        lo=w[0]
        hi=min(left-(t-1-len(w))*lo,12-sum(w[-(r-1):]))
        if len(w)==t-1:lo=max(lo,left)
        for x in range(lo,hi+1):yield from rec(w+(x,),left-x)
    for x in range(1,30//t+1):yield from rec((x,),30-x)

def certify(s,b):
    v=[ord(y)-97 for y in s]
    pairs=[(i,j) for j in range(len(v)) for i in range(j)]
    def red(i,j):
        a,c=sorted((v[i],v[j]))
        return a!=c and b[c*(c-1)//2+a]=="1"
    es=[(i+1,j+1) for i,j in pairs if red(i,j)]
    tri=sum(red(i,j) and red(i,k) and red(j,k)
            for i,j,k in itertools.combinations(range(len(v)),3))
    L=R={(i,j):int(not red(i,j)) for i,j in pairs}
    for size in range(3,14):
        L,R=({(i,j):sum(R[h,j] for h in range(i+1,j)) if not red(i,j) else 0
              for i,j in pairs},
             {(i,j):sum(L[i,h] for h in range(i+1,j)) if not red(i,j) else 0
              for i,j in pairs})
        if size==12:ap12=sum(L.values())
    print("Independent counts (n, red edges, triangles, AP12, AP13):",
          (len(s),len(es),tri,ap12,sum(L.values())),flush=True)
    assert tri==sum(L.values())==0
    if len(s)==30:print("Witness word:",s,"red edge set:",es,flush=True)

jobs=list(candidates(3))+list(candidates(4))
print("Unrestricted positive-weight orbits at 171 edges on each quotient:",
      sorted(Counter(len(w) for w,b in jobs).items()),flush=True)
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    def run(w,b,ms,fixed="-"):
        inp=f"{len(w)} {' '.join(map(str,w))} {b} {fixed}\n"
        return subprocess.check_output([str(p/"s"),str(ms)],input=inp,text=True).split()
    ctrl="".join(chr(97+int(v)) for v in "30303030304404444411221122121")
    b5="".join(str(int(f"{j}{i}" in {"02","04","13","14","23"}))
               for i in range(5) for j in range(i))
    a=run([ctrl.count(chr(97+i)) for i in range(5)],b5,1000,ctrl)
    assert a[0]=="SAT" and a[-1]==ctrl
    certify(a[-1],b5)
    end=time.monotonic()+245
    states=Counter();nodes=Counter();prefix=Counter();unfinished=[]
    for i,(w,b) in enumerate(jobs):
        ms=max(20,int(1000*(end-time.monotonic())/(len(jobs)-i)))
        o=run(w,b,ms)
        states[len(w),o[0]]+=1;nodes[len(w)]+=int(o[1]);prefix[len(w)]+=int(o[3])
        if o[0]=="SAT":certify(o[-1],b)
        if o[0]=="partial":unfinished.append(w)
    print("Search totals:",sorted(states.items()),flush=True)
    print("Visited prefixes by quotient:",sorted(nodes.items()),
          "cuts from the disjoint-12-clique rule:",sorted(prefix.items()),flush=True)
    print("Unfinished weight vectors:",unfinished,flush=True)
```

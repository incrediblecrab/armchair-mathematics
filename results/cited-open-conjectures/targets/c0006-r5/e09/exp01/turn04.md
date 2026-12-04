```python
import itertools, shutil, subprocess, tempfile, time
from collections import Counter
from pathlib import Path

# Rebuild the eight-class family from scratch. Relabel its quotient as Z/8,
# with red differences 3,4,5. Enumerate all positive weights, not just the
# 15 orbits obtained from dense U. A blue clique lies in a consecutive triple.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int t,n,red[16],blue[16],w[16],leftw[16],word[31],best[31],rr[31],rc[31],cc[31];
int cnt[1<<8],past[31][1<<8],S[256],Z[256],ns;
int fixedword[31],fixedN,slack;
struct Clique{int mask,used=0,seq[13]={};};
vector<Clique> qs;
long long nodes,cut[8];int deepest;
Clock::time_point deadline;

bool cliqueOK(int p,int x){
    for(auto &q:qs){
        int u=q.used;
        if(!((q.mask>>x)&1)){
            if(u>=7 && !((red[x]>>q.seq[13-u])&1) &&
                         !((red[x]>>q.seq[14-u])&1))return false;
        }else{
            int h=u+1;
            if(h<7)continue;
            int k=0;
            for(int i=0;i<p && k<=6;++i){
                int y=word[i];
                if((q.mask>>y)&1){++k;continue;}
                int a=(k==6?7:12-k),b=(k==6?7:min(12,13-k));
                if(h==b && !((red[y]>>x)&1) &&
                           (a==b||!((red[y]>>q.seq[a])&1)))return false;
            }
            // Every still unplaced outsider needs a red neighbour among
            // the first 14-h clique vertices (all remaining gaps are late).
            int guard=0;
            for(int j=1;j<=14-h;++j)guard|=red[j==h?x:q.seq[j]];
            for(int y=0;y<t;++y)if(leftw[y] && !(((guard|q.mask)>>y)&1))return false;
        }
    }
    return true;
}
bool visit(int p,int lost,int support,int common){
    ++nodes;deepest=max(deepest,p);
    if((nodes&8191)==0 && Clock::now()>deadline)throw 1;
    if(p==n)return true;
    // Exact biclique extension. S,Z are opposite sides of a complete
    // blue bipartite relation on types (loops are blue). An inner path
    // with minimum i in S can be wrapped by j earlier S-vertices and
    // j unplaced Z-vertices, in ANY order of the unplaced vertices.
    int remainZ[256]={};
    for(int z=0;z<ns;++z)
        for(int v=Z[z];v;v&=v-1)remainZ[z]+=leftw[__builtin_ctz(v)];
    for(int x=0;x<t;++x)if(leftw[x] && (p>=fixedN || x==fixedword[p])){
        int sup=support|(1<<x),com=common&red[x];
        bool fail=false;
        for(auto &q:qs)if(!(sup&q.mask)&&!(com&q.mask)){fail=true;break;}
        if(fail){++cut[0];continue;}
        if(!cliqueOK(p,x)){++cut[1];continue;}
        word[p]=x;
        int change[31],old[31],nc=0,edit[31],ne=0,c=0,mr=1,reason=-1;
        best[p]=1;rr[p]=0;
        for(int i=p-1;i>=0;--i)if(blue[x]>>word[i]&1){
            // best[i] is max previous left-start path length with minimum i,
            // or 1 for the singleton. mr is max right-start length in the
            // current column strictly inside (i,p), likewise initially 1.
            int L=1+mr,R=1+best[i];mr=max(mr,R);
            if(L>=13){reason=2;break;}
            if(L>best[i]){
                change[nc]=i;old[nc++]=best[i];best[i]=L;
            }
            if(c<=rr[i])++c;
            else if(rr[i]==5){reason=3;break;}
            else{edit[ne++]=i;++rr[i];}
        }
        int loss=lost+cc[p]-c;
        if(reason<0 && loss>slack)reason=3;
        --leftw[x];
        if(reason<0){
            int need=loss,tail[16]={};
            for(int y=0;y<t;++y)
                for(int v=blue[y];v;v&=v-1)tail[y]+=leftw[__builtin_ctz(v)];
            for(int i=0;i<=p;++i)need+=max(0,rc[i]-rr[i]-tail[word[i]]);
            if(need>slack)reason=4;
        }
        if(reason<0){
            for(int z=0;z<ns;++z)past[p][z]=cnt[z];
            // Only a new minimum or an increased best[i] needs testing:
            // all other inner paths already faced a superset of this tail.
            for(int j=0;j<=nc && reason<0;++j){
                int i=(j==nc?p:change[j]),k=(14-best[i])/2;
                for(int z=0;z<ns;++z)if((S[z]>>word[i]&1) && past[i][z]>=k &&
                                            remainZ[z]-(Z[z]>>x&1)>=k){
                    reason=5;break;
                }
            }
        }
        if(reason<0){
            for(int z=0;z<ns;++z)cnt[z]+=S[z]>>x&1;
            for(auto &q:qs)if(q.mask>>x&1)q.seq[++q.used]=x;
            if(visit(p+1,loss,sup,com))return true;
            for(auto &q:qs)if(q.mask>>x&1)--q.used;
            for(int z=0;z<ns;++z)cnt[z]-=S[z]>>x&1;
        }else ++cut[reason];
        ++leftw[x];
        while(ne)--rr[edit[--ne]];
        while(nc){--nc;best[change[nc]]=old[nc];}
    }
    return false;
}
int main(int argc,char**argv){
    int ms=stoi(argv[1]);
    while(cin>>t){
        n=0;
        for(int i=0;i<t;++i){cin>>w[i];leftw[i]=w[i];n+=w[i];red[i]=0;}
        string b,control;cin>>b>>control;
        int E=0,ix=0,full=(1<<t)-1;
        for(int i=0;i<t;++i)for(int j=0;j<i;++j)if(b[ix++]=='1'){
            red[i]|=1<<j;red[j]|=1<<i;E+=w[i]*w[j];
        }
        for(int i=0;i<t;++i)blue[i]=full^red[i];
        qs.clear();ns=0;
        for(int s=1;s<=full;++s){
            int k=0,z=full;
            for(int v=s;v;v&=v-1){
                int i=__builtin_ctz(v);k+=w[i];z&=blue[i];
            }
            if((s&z)==s && k==12){Clique q;q.mask=s;qs.push_back(q);}
            if(z){
                int ss=full;for(int v=z;v;v&=v-1)ss&=blue[__builtin_ctz(v)];
                if(ss==s){S[ns]=s;Z[ns]=z;cnt[ns++]=0;}
            }
        }
        int slots=0;
        for(int p=0;p<n;++p){
            cc[p]=min(6,(p+1)/2);rc[p]=min(5,(n-1-p)/2);slots+=cc[p]+rc[p];
        }
        slack=slots-(n*(n-1)/2-E);
        fixedN=control=="-"?0:control.size();
        for(int i=0;i<fixedN;++i)fixedword[i]=control[i]-'0';
        nodes=deepest=0;fill(cut,cut+8,0);
        deadline=Clock::now()+chrono::milliseconds(ms);
        bool done=true,found=false;
        try{if(slack>=0)found=visit(0,0,0,full);}catch(int){done=false;}
        for(int i=0;i<t;++i)cout<<w[i]<<",";
        cout<<" "<<E<<" "<<(found?"SAT":done?"UNSAT":"partial")<<" "<<nodes<<" "<<deepest;
        for(int j=0;j<6;++j)cout<<" "<<cut[j];
        if(found){cout<<" word=";for(int i=0;i<n;++i)cout<<word[i];}
        cout<<endl;
    }
}
"""

def exact(word,b):
    n=len(word)
    def red(i,j):
        a,c=sorted((int(word[i]),int(word[j])))
        return a!=c and b[c*(c-1)//2+a]=="1"
    edges=[(i+1,j+1) for j in range(n) for i in range(j) if red(i,j)]
    triangles=sum(red(i,j) and red(i,k) and red(j,k)
                  for k in range(n) for j in range(k) for i in range(j))
    L=R={(i,j):int(not red(i,j)) for j in range(n) for i in range(j)}
    for _ in range(3,14):
        L,R=({(i,j):sum(R[h,j] for h in range(i+1,j)) if not red(i,j) else 0
              for i,j in L},
             {(i,j):sum(L[i,h] for h in range(i+1,j)) if not red(i,j) else 0
              for i,j in R})
    print("Independent certificate:",n,len(edges),triangles,sum(L.values()),flush=True)
    assert triangles==sum(L.values())==0
    if n==30:print("Ordered red edge set:",edges,flush=True)

def line(w,b,s="-"):
    return f"{len(w)} {' '.join(map(str,w))} {b} {s}\n"
def enumerate_weights():
    # Pick a minimum-weight class as 0; break all remaining dihedral symmetry.
    def gen(a,left):
        if len(a)==7:
            if left<a[0] or left+a[-1]+a[-2]>12:return
            w=a+(left,)
            if max(w[-2]+left+w[0],left+w[0]+w[1])>12:return
            if any(w>v[i:]+v[:i] for v in (w,w[::-1]) for i in range(8)):return
            E=sum(w[i]*(w[(i+3)%8]+w[(i+4)%8]+w[(i+5)%8]) for i in range(8))//2
            if E>=172:yield E,w
            return
        for x in range(a[0],left-(7-len(a))*a[0]+1):
            if len(a)>=2 and a[-2]+a[-1]+x>12:break
            yield from gen(a+(x,),left-x)
    for x in (1,2,3):yield from gen((x,),30-x)

graphs=sorted(enumerate_weights())
bits="".join(str(int(i-j in (3,4,5))) for i in range(8) for j in range(i))
ctrl="30303030304404444411221122121"
b5="".join(str(int(f"{j}{i}" in {"02","04","13","14","23"}))
           for i in range(5) for j in range(i))
print("All eight-class orbits at >=172, by edge count:",sorted(Counter(e for e,w in graphs).items()),flush=True)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(src)
    exe=path/"s"
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",
                    str(path/"s.cpp"),"-o",str(exe)],check=True)
    def run(inp,ms):
        return subprocess.check_output([str(exe),str(ms)],input=inp,text=True).strip()
    control=run(line([ctrl.count(str(i)) for i in range(5)],b5,ctrl),3000)
    print("Fixed full 29-vertex positive control:",control,flush=True)
    assert " SAT " in control
    exact(control.split("word=")[1],b5)
    jobs=[(e,w,bits) for e,w in graphs]+[(180,(6,)*5,b5)]
    # Give every orbit a first pass; recycle the time saved by easy cases.
    end=time.monotonic()+250
    stats=Counter();residual=[]
    for i,(e,w,b) in enumerate(jobs):
        ms=max(20,int(1000*(end-time.monotonic())/(len(jobs)-i)))
        ans=run(line(w,b),ms)
        state=ans.split()[2];stats[e,state]+=1
        if state=="partial":residual.append(w)
        if state=="SAT":exact(ans.split("word=")[1],b)
        print(ans,flush=True)
    print("Totals:",sorted(stats.items()),"unfinished weights:",residual,flush=True)
```

```python
from itertools import combinations
from collections import Counter
from random import Random
from time import monotonic
import os, shutil, tempfile, subprocess

# The first component is a deliberately restrictive rim patch. Along a rim
# path P, add a hub h, trisect every triangle h,P[i],P[i+1] by a new vertex,
# and add a rim ear t on h,P[0]. Its external neighbors are exactly P.
# Each trisection vertex sees {h,P[i],P[i+1]}; t sees {h,P[0]}.
# Hence the exact table is: consecutive colors differ and a color is
# missing on P. Conversely give h the missing color and let a free ear or
# trisection vertex supply a third color to h if P uses only two.
rng=Random(40104)
disks=[]
def mesh(w,h):
    F=[]
    for y in range(h-1):
        for x in range(w-1):
            a=y*w+x; b,c,d=a+1,a+w+1,a+w
            F+= [(a,b,c),(a,c,d)] if rng.randrange(2) else [(a,b,d),(b,c,d)]
    return F
def ann(r,k):
    while True:
        t=[0]*r
        for i in range(k): t[rng.randrange(r)]+=1
        if max(t)<k: break
    F=[]; j=0
    for i,s in enumerate(t):
        for _ in range(s):
            F.append((i,r+j,r+(j+1)%k)); j=(j+1)%k
        F.append((i,(i+1)%r,r+j))
    if rng.randrange(3)==0:
        F.extend((r+i,r+(i+1)%k,r+k) for i in range(k))
    else:
        p=list(range(r,r+k))
        while len(p)>3:
            j=rng.randrange(len(p)); F.append((p[j-1],p[j],p[(j+1)%len(p)])); p.pop(j)
        F.append(tuple(p))
    return F
for j in range(14):
    for w,h in ((4,4),(5,3),(6,3)):
        disks.append(('mesh',(w,h,j),mesh(w,h)))
    for r,k in ((7,5),(8,6),(9,5),(10,6),(7,8),(10,7)):
        disks.append(('ann',(r,k,j),ann(r,k)))

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
int pop(int s){return __builtin_popcount(s);}
int lo(int s){return __builtin_ctz(s);}
#define EACH(v,s) for(int zz##v=(s),v;zz##v&&((v=lo(zz##v)),true);zz##v&=zz##v-1)
using Word=unsigned;
int n,m,id,N[32],fm[64],C[32],F[64][3],B,bd,H[32],ord[32],nt,touched;
uint64_t M,inc[32];
vector<int> rim;
struct Path{
    vector<int> p;
    int mask,sh;
    unordered_map<Word,int> rows;
};
vector<Path> paths;
unordered_map<Word,bool> BT;
struct Rec{
    int id=-1,B;vector<int>P; long long a=2,b=1;array<int,4>bin;array<int,5>sb;
};
map<string,Rec> best;
struct Stats{
    long long disks=0,components=0,pairs=0,two=0,miss=0,misswords=0,rows=0,joint=0;
    long long hist[20]={};
};
map<string,Stats> stats;
Word encode(int mask){
    int names[4]={-1,-1,-1,-1},next=0;
    Word word=0;
    EACH(v,mask){
        int &t=names[C[v]];
        if(t<0)t=next++;
        word=(word<<2)|t;
    }
    return word;
}
bool extend(int left){
    int pick=0,best=40;
    EACH(v,B){
        int avail=N[v]&left,seen=0;
        EACH(w,N[v]&~left)seen|=1<<C[w];
        int need=min(3,pop(N[v]))-pop(seen);
        if(need<=0)continue;
        int slack=pop(avail)-need;
        if(slack<0)return false;
        if(slack<best){best=slack;pick=avail&-avail;}
    }
    if(!pick)return true;
    for(int c=0;c<4;c++){
        C[lo(pick)]=c;
        if(extend(left^pick))return true;
    }
    return false;
}
void enumerateH(int i){
    if(i==nt){
        Word w=encode(bd);
        auto it=BT.find(w);
        bool y=it==BT.end()?BT.emplace(w,extend(B)).first->second:it->second;
        for(auto &p:paths){
            int names[4]={-1,-1,-1,-1},next=0;
            Word w=0;
            for(int v:p.p){
                int &u=names[C[v]];
                if(u<0)u=next++;
                w=(w<<2)|u;
            }
            p.rows[w]|=y;
        }
        return;
    }
    int v=ord[i],seen=0;EACH(w,H[v])seen|=1<<C[w];
    for(int c=0;c<4;c++)if(!(seen>>c&1)){C[v]=c;enumerateH(i+1);}
}
void record(string key,int num,int den,Path &p,array<int,4>b,array<int,5>s){
    Rec &r=best[key];
    if(den&&num*r.b<den*r.a)r={id,B,p.p,num,den,b,s};
}
void run(Stats &st){
    int len=rim.size();
    paths.clear();
    for(int i=0;i<len;i++){
        int ps=0;vector<int>p;
        for(int k=1;k<=min(10,len-1);k++){
            int v=rim[(i+k-1)%len];if((B>>v)&1)break;
            p.push_back(v);ps|=1<<v;
            if(k>=4 && pop(ps&bd)>=2)paths.push_back({p,ps,ps&bd,{}});
        }
    }
    if(paths.empty())return;
    st.components++;
    fill(H,H+n,0);
    for(int i=0;i<m;i++)if((M>>i)&1)for(int v:F[i])H[v]|=fm[i]^(1<<v);
    int f=__builtin_ctzll(M),used=fm[f];nt=0;
    for(int j=0;j<3;j++)C[F[f][j]]=j;
    while(used!=touched){
        int best=-1,w=-1;
        EACH(v,touched^used){
            int score=32*pop(H[v]&used)+pop(H[v]);
            if(score>best){best=score;w=v;}
        }
        H[w]&=used;ord[nt++]=w;used|=1<<w;
    }
    BT.clear();enumerateH(0);
    for(auto &p:paths){
        array<int,4>b{};array<int,5>s{};
        unordered_map<Word,int> shared;
        for(auto &kv:p.rows){
            int k=p.p.size(),seen=0,last=-1;bool x=true;
            Word w=kv.first;
            for(int i=k-1;i>=0;i--){
                int c=w&3;w>>=2;C[p.p[i]]=c;
                if(last==c)x=false;
                seen|=1<<c;last=c;
            }
            x=x&&seen!=15;
            int y=kv.second;
            b[x+2*y]++;
            shared[encode(p.sh)]|=x+2*y+4*(x&&y);
        }
        for(auto kv:shared)s[kv.second==7?4:kv.second]++;
        if(!b[3]){
            cout<<"EMPTY "<<id<<" "<<B<<" "<<p.p.size();
            for(int v:p.p)cout<<" "<<v;
            cout<<" single "<<b[1]<<" "<<b[2]<<endl;exit(0);
        }
        int j=b[3],rows=p.rows.size();
        st.pairs++;st.hist[pop(p.sh)]++;st.joint+=j;st.rows+=rows;
        st.two+=b[1]&&b[2];st.miss+=s[3]!=0;st.misswords+=s[3];
        record("joint_over_all",j,rows,p,b,s);
        if(b[1]&&b[2])record("joint_over_smaller",j,j+min(b[1],b[2]),p,b,s);
        if(s[3])record("shared_joint_over_common",s[4],s[3]+s[4],p,b,s);
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    string g;auto start=chrono::steady_clock::now();
    while(cin>>id>>g>>n>>m){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>208)break;
        int mult[32][32]={};
        fill(N,N+n,0);fill(inc,inc+n,0);
        for(int i=0;i<m;i++){
            fm[i]=0;for(int &v:F[i]){cin>>v;fm[i]|=1<<v;inc[v]|=1ULL<<i;}
            for(int v:F[i]){N[v]|=fm[i]^(1<<v);for(int w:F[i])mult[v][w]++;}
        }
        int radj[32]={};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&mult[i][j]==1)radj[i]|=1<<j;
        rim.clear();
        int t=0;while(!radj[t])t++;
        int last=0,z=t;
        do{rim.push_back(z);int next=lo(radj[z]&~last);last=1<<z;z=next;}while(z!=t);
        auto &st=stats[g];st.disks++;
        int full=(1<<n)-1;
        for(B=1;B<=full;B++){
            if(pop(B)>8)continue;
            int front=B&-B,done=0;bd=0;
            M=(1ULL<<m)-1;
            while(front){
                int v=lo(front);done|=1<<v;bd|=N[v];M&=~inc[v];
                front=(front|N[v])&B&~done;
            }
            if(done!=B || !M)continue;
            touched=full^B;bool ok=true;
            EACH(v,touched)if(!(inc[v]&M)){ok=false;break;}
            if(!ok)continue;
            bd&=~B;run(st);
        }
    }
    for(auto &kv:stats){
        auto &s=kv.second;
        cout<<"GROUP "<<kv.first<<" disks "<<s.disks<<" components "<<s.components<<" pairs "<<s.pairs
            <<" seam_rows "<<s.rows<<" joint "<<s.joint<<" two_sided "<<s.two
            <<" missed_shared "<<s.miss<<" missed_words "<<s.misswords<<" shared_hist";
        for(int i=0;i<20;i++)if(s.hist[i])cout<<" "<<i<<":"<<s.hist[i];cout<<"\n";
    }
    for(auto &kv:best){
        auto &r=kv.second;
        cout<<"MIN "<<kv.first<<" "<<r.a<<"/"<<r.b<<" "<<r.id<<" "<<r.B<<" "<<r.P.size();
        for(int v:r.P)cout<<" "<<v;
        cout<<" bins";for(int x:r.bin)cout<<" "<<x;
        cout<<" sharedbins";for(int x:r.sb)cout<<" "<<x;cout<<"\n";
    }
}
'''
def verify(idx,B,P):
    from pysat.solvers import Solver
    g,params,Fs=disks[idx]; F=Fs[:]; n=max(map(max,F))+1
    h,t=n,n+1
    for i,(v,w) in enumerate(zip(P,P[1:])):
        z=n+i+2
        F.extend(((v,w,z),(w,h,z),(h,v,z)))
    F.append((h,P[0],t))
    A=set(range(n,n+len(P)+1)); B={i for i in range(n) if B>>i&1}
    U=A|B
    M=[i for i,f in enumerate(F) if U.isdisjoint(f)]
    T={v for i in M for v in F[i]}
    assert T==set(range(n+len(A)))-U
    adj=[set() for _ in range(n+len(A))]
    edges=Counter(tuple(sorted(e)) for f in F for e in combinations(f,2))
    assert set(edges.values())=={1,2} and len(adj)-len(edges)+len(F)==1
    for v,w in edges: adj[v].add(w);adj[w].add(v)
    assert not any(adj[v]&B for v in A)
    for i in M:
        x=len(adj);adj.append(set(F[i]))
        for v in F[i]:adj[v].add(x)
    def lit(v,c):return 4*v+c+1
    with Solver(name='g3') as sol:
        for v,S in enumerate(adj):
            sol.add_clause([lit(v,c) for c in range(4)])
            for c,d in combinations(range(4),2):sol.add_clause([-lit(v,c),-lit(v,d)])
            for bad in combinations(range(4),min(3,len(S))-1):
                sol.add_clause([lit(w,c) for w in S for c in range(4) if c not in bad])
        sat=sol.solve();word=None
        if sat:
            mod=set(sol.get_model())
            word=[next(c for c in range(4) if lit(v,c) in mod) for v in range(len(adj))]
            assert all(len({word[w] for w in S})>=min(3,len(S)) for S in adj)
    return dict(disk=(g,params),F=F,M=M,A=sorted(A),B=sorted(B),P=P,original_sat=sat,
                witness=word and ''.join(map(str,word)))

data='\n'.join(f"{i} {g} {max(map(max,F))+1} {len(F)} "+
               ' '.join(map(str,(v for f in F for v in f)))
               for i,(g,params,F) in enumerate(disks))
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'stress')
    subprocess.run([shutil.which('g++') or 'clang++','-std=c++17','-O3','-x','c++','-','-o',exe],
                   input=src,text=True,check=True)
    res=subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
for line in res.stdout.splitlines():
    print(line)
    x=line.split()
    if x[0] in ('MIN','EMPTY'):
        off=3 if x[0]=='MIN' else 1
        i,b,k=map(int,x[off:off+3])
        print('REBUILD',verify(i,b,list(map(int,x[off+3:off+3+k]))))
```

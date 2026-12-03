```python
import shutil, subprocess, tempfile
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="p9c4-place-", dir=".")).resolve()
src = w/"place.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t;
using Clock=chrono::steady_clock;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcount(x);}
struct G{
    int n=0;
    U r[28]{},b[28]{};
    void red(int i,int j){r[i]|=bit(j);r[j]|=bit(i);}
    void blue(int i,int j){b[i]|=bit(j);b[j]|=bit(i);}
};
bool close(G &g){
    const int n=g.n;
    U all=bit(n)-1;
    int L[28][28],R[28][28],P[28][28],Q[28][28];
    for(;;){
        for(int i=0;i<n;++i){
            if(g.r[i]&g.b[i])return false;
            L[i][i]=R[i][i]=1;
        }
        for(int h=1;h<n;++h)for(int i=0,j=h;j<n;++i,++j){
            int x=L[i+1][j],y=R[i][j-1];
            if(g.r[i]&bit(j)){
                L[i][j]=max(x,y+1);R[i][j]=max(y,x+1);
                if(max(L[i][j],R[i][j])>8)return false;
            }else{L[i][j]=x;R[i][j]=y;}
        }
        for(int h=n-1;h>=0;--h)for(int i=0,j=h;j<n;++i,++j){
            P[i][j]=i?max(P[i-1][j],(g.r[i-1]&bit(j))?1+Q[i-1][j]:0):0;
            Q[i][j]=j+1<n?max(Q[i][j+1],(g.r[i]&bit(j+1))?1+P[i][j+1]:0):0;
            if(h && max(P[i][j]+R[i][j-1],Q[i][j]+L[i+1][j])>=8)
                g.blue(i,j);
        }
        U more[28]{};
        for(int i=0;i<n;++i){
            int d=pc(g.b[i]);
            if(d>16)return false;
            if(d==16)more[i]=all&~(bit(i)|g.b[i]);
            for(int j=i+1;j<n;++j){
                U common=g.b[i]&g.b[j];
                if(!common)continue;
                U in=bit(j)-bit(i+1);
                if((common&in)&&(common&~in))return false;
                U opp=(common&in)?~in:in;
                more[i]|=g.b[j]&opp&~bit(i);
                more[j]|=g.b[i]&opp&~bit(j);
            }
        }
        bool change=false;
        for(int i=0;i<n;++i){
            if((more[i]|g.r[i])&g.b[i])return false;
            U e=more[i]&~g.r[i];
            while(e){change=true;g.red(i,__builtin_ctz(e));e&=e-1;}
        }
        if(!change)break;
    }
    // With >=210 blue edges and degrees <=16 the total deficit is <=28.
    int loss=0;
    for(int i=0;i<n;++i)loss+=max(0,pc(g.r[i])-11);
    return loss<=28;
}
G insert(const G &g,int at){
    G t;t.n=g.n+1;
    U low=bit(at)-1;
    for(int i=0;i<g.n;++i){
        int j=i+(i>=at);
        t.r[j]=(g.r[i]&low)|((g.r[i]&~low)<<1);
        t.b[j]=(g.b[i]&low)|((g.b[i]&~low)<<1);
    }
    return t;
}
struct Slot{int gap,side;};
struct Seed{unsigned word;int cut;G g;vector<Slot> slots;};
G addx(const G&g,int at,int hub,U Y,int side){
    G t=insert(g,at);
    hub+=(hub>=at);
    U low=bit(at)-1;
    Y=(Y&low)|((Y&~low)<<1);
    t.red(hub,at);
    int a=min(hub,at),b=max(hub,at);
    U in=bit(b)-bit(a+1);
    U no=Y&(side?~in:in);
    while(no){t.red(at,__builtin_ctz(no));no&=no-1;}
    return t;
}

long long tries[12]{},kept[12]{},leaves=0,hard=0,refuted=0,checks=0;
long long incomplete=0,finished=0,emptySeeds=0;
int testIncomplete=0;
Clock::time_point deadline;
U firstY;
vector<int> choice;
bool witness=false;
void certify(const G &g){
    int lo=0,hi=0,cyc=0,n9=0,n4=0;
    auto red=[&](int i,int j){return !(g.b[i]&bit(j));};
    U v=bit(9)-1;
    while(v<bit(28)){
        int a[9];U u=v;
        for(int j=0;j<9;j++){a[j]=__builtin_ctz(u);u&=u-1;}
        bool l=true,r=true;
        const int T[]={0,8,1,7,2,6,3,5,4};
        for(int j=1;j<9;j++){l &= red(a[T[j-1]],a[T[j]]);r &= red(a[8-T[j-1]],a[8-T[j]]);}
        lo+=l;hi+=r;++n9;
        U b=v&-v,t=v+b;v=t+(((t^v)/b)>>2);
    }
    for(int a=0;a<28;a++)for(int b=a+1;b<28;b++)for(int c=b+1;c<28;c++)for(int d=c+1;d<28;d++){
        ++n4;cyc+=!red(a,b)&&!red(b,c)&&!red(c,d)&&!red(a,d);
    }
    printf("EXPLICIT WITNESS blue adjacency rows (absolute bits):");
    for(int i=0;i<28;i++)printf(" %x",g.b[i]);
    printf("\ncounts %d %d %d %d %d\n",n9,lo,hi,n4,cyc);fflush(stdout);
    assert(n9==6906900&&n4==20475&&!lo&&!hi&&!cyc);
    witness=true;
}
// A bounded DPLL at a full placement. Unknown edges are freely branched.
// Returning 0 means no conclusion; -1 is a fully explored contradiction.
int finish(G g,int &budget){
    if(--budget<0)return 0;
    ++checks;
    int bi=-1,bj=-1,best=-1;
    for(int i=0;i<28;i++)for(int j=i+1;j<28;j++)if(!((g.r[i]|g.b[i])&bit(j))){
        int w=pc(g.b[i])+pc(g.b[j])+pc(g.b[i]&g.b[j])*2;
        if(w>best){best=w;bi=i;bj=j;}
    }
    if(bi<0){certify(g);return 1;}
    for(int c=0;c<2;c++){
        G t=g;
        if(!c)t.blue(bi,bj);else t.red(bi,bj);
        if(close(t)){int z=finish(t,budget);if(z>=0)return z;}
    }
    return -1;
}
void dfs(const Seed&s,const G&g,int hub,U Y,int depth,int mingap){
    if(testIncomplete||witness)return;
    if((tries[1]+tries[2]+tries[3]+tries[4]+tries[5]+tries[6]+tries[7]+tries[8]+tries[9]+tries[10]+tries[11])%64==0 &&
       Clock::now()>deadline){testIncomplete=1;return;}
    if(depth==11){
        ++leaves;int budget=64;
        int res=finish(g,budget);
        if(res<0)++refuted;else if(!res)++hard;
        return;
    }
    for(auto z:s.slots){
        if(z.gap<mingap)continue;
        int at=z.gap+depth;
        G t=addx(g,at,hub,Y,z.side);
        ++tries[depth+1];
        if(!close(t))continue;
        ++kept[depth+1];
        U low=bit(at)-1,ny=(Y&low)|((Y&~low)<<1);
        dfs(s,t,hub+(hub>=at),ny,depth+1,z.gap);
        if(testIncomplete||witness)return;
    }
}
int main(){
    vector<Seed> seeds;
    map<int,int> forced,slots;
    for(U w=0;w<65536;w++){
        if(pc(w)!=8)continue;
        int b=0;bool ok=true;
        for(int k=0;k<16;k++){b+=(w&bit(k))?1:-1;if(b<0)ok=false;}
        if(!ok)continue;
        // A reversal interchanges O/I and changes the natural cut u to 16-u.
        // Keep both reflected words at u=8; the duplicate cannot omit a case.
        for(int u=0;u<=8;u++){
            Seed s{w,u,{},{}};
            s.g.n=17;
            for(int i=0;i<16;++i){
                int a=(u+1+i)%17;
                s.g.blue(u,a);
                for(int j=i+1;j<16;++j)
                    if(!(w&bit(i))||(w&bit(j)))s.g.red(a,(u+1+j)%17);
            }
            if(!close(s.g))continue;
            int B=0;for(int i=0;i<17;i++)B+=pc(s.g.b[i]);
            ++forced[B/2-16];
            U Y=(bit(17)-1)^bit(u);
            for(int at=0;at<=17;at++)for(int side=0;side<2;side++){
                G t=addx(s.g,at,u,Y,side);
                if(close(t))s.slots.push_back({at,side});
            }
            ++slots[s.slots.size()];seeds.push_back(s);
        }
    }
    printf("Hub templates up to cut reflection: %zu\nForced blue Y-Y edges (edges:templates):",seeds.size());
    for(auto [k,v]:forced)printf(" %d:%d",k,v);
    printf("\nSingle-X gap/side options:");for(auto [k,v]:slots)printf(" %d:%d",k,v);puts("");fflush(stdout);
    auto global=Clock::now();
    for(size_t i=0;i<seeds.size()&&!witness;i++){
        auto &s=seeds[i];
        // Fair deterministic enumeration order, time-capped separately per seed.
        deadline=Clock::now()+chrono::milliseconds(2080);
        testIncomplete=0;
        long long oldhard=hard,oldleaves=leaves;
        dfs(s,s.g,s.cut,(bit(17)-1)^bit(s.cut),0,0);
        if(testIncomplete)++incomplete;
        else{++finished;if(hard==oldhard&&!witness)++emptySeeds;}
        if(i<5||(i+1)%10==0||i+1==seeds.size()){
            printf("seed %zu/%zu word %04x cut %d complete %d K28 leaves %lld unclosed %lld; cumulative fully excluded seeds %lld\n",
                   i+1,seeds.size(),s.word,s.cut,!testIncomplete,leaves-oldleaves,hard-oldhard,emptySeeds);
            fflush(stdout);
        }
        if(chrono::duration<double>(Clock::now()-global).count()>263)break;
    }
    printf("Insertion depth: candidates/survived\n");
    for(int i=1;i<=11;i++)printf("%d:%lld/%lld ",i,tries[i],kept[i]);
    printf("\ncompleted/timed-out/excluded templates %lld/%lld/%lld; K28 leaves %lld, fully refuted leaves %lld, unresolved leaves %lld, coloring DPLL nodes %lld\n",
           finished,incomplete,emptySeeds,leaves,refuted,hard,checks);
}
''')
cxx=shutil.which("c++") or shutil.which("g++")
assert cxx
exe=w/"place"
subprocess.run([cxx,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True,timeout=20)
subprocess.run([str(exe)],check=True,timeout=273)
```

```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess, shutil, time

# Enumerate complete rows of a saturated centre, not rows taken from the
# 24-vertex witness. Insert its ten blue neighbours in all possible gaps.
# At every insertion close the partial colouring under both forbidden
# patterns. Each AP8 role of an edge has an independent outer and inner
# extension; their intersection tests even an as-yet uncoloured edge.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using I=uint64_t;
inline U bit(int i){return U(1)<<i;}
inline int pc(U x){return __builtin_popcount(x);}
inline int lo(U x){return __builtin_ctz(x);}
inline U low(int n){return bit(n)-1;}
struct G {
    int n=0,centre=0;
    U b[25]{},r[25]{};
    bool paint(int i,int j,bool blue,bool &change) {
        U *p=blue?b:r, *q=blue?r:b;
        if(q[i]&bit(j)) return false;
        if(!(p[i]&bit(j))) {
            p[i]|=bit(j);p[j]|=bit(i);change=true;
        }
        return true;
    }
    void insert(int at){
        for(int i=n;i>=0;--i){
            if(i==at){b[i]=r[i]=0;continue;}
            int j=i-(i>at);
            U x=b[j],y=r[j],mask=low(at);
            b[i]=(x&mask)|((x&~mask)<<1);
            r[i]=(y&mask)|((y&~mask)<<1);
        }
        centre+=(at<=centre);++n;
    }
    bool ap(bool &change){
        unsigned char outer[25][25],col[25]{};
        for(int i=0;i<n;++i){
            int row=0;
            for(int j=n-1;j>i;--j){
                int z=1|((col[j]&21)<<1)|((row&42)<<1);
                outer[i][j]=z;
                if(b[i]&bit(j)){row|=z;col[j]|=z;}
            }
        }
        fill(col,col+n,0);
        for(int i=n-1;i>=0;--i){
            int row=0;
            for(int j=i+1;j<n;++j){
                int z=64|((col[j]&42)>>1)|((row&84)>>1);
                if((outer[i][j]&z) && !paint(i,j,false,change))return false;
                if(b[i]&bit(j)){row|=z;col[j]|=z;}
            }
        }
        return true;
    }
    bool mc(bool &change){
        for(int i=0;i<n;++i){
            U one=0,two=0;
            for(int d=1;d<n;++d){
                int j=i+d;if(j>=n)j-=n;
                if((r[j]&two) && !paint(i,j,true,change))return false;
                if(r[j]&one)two|=bit(j);
                if(r[i]&bit(j))one|=bit(j);
            }
        }
        return true;
    }
    bool close(int D) {
        U all=low(n);
        bool change=true;
        while(change){
            change=false;
            if(!ap(change)||!mc(change))return false;
            int mn[25],mx[25],sum=0,upper=(25-n)*14;
            for(int i=0;i<n;++i){
                mn[i]=max(0,pc(b[i])-10);mx[i]=14-pc(r[i]);
                if(i==centre)mx[i]=0;
                if(mn[i]>mx[i])return false;
                sum+=mn[i];upper+=mx[i];
            }
            if(sum>D || (n==25 && upper<D))return false;
            for(int i=0;i<n;++i){
                int lb=mn[i],ub=min(mx[i],D-sum+mn[i]);
                if(n==25)lb=max(lb,D-upper+mx[i]);
                if(lb>ub)return false;
                U unk=all&~(r[i]|b[i]|bit(i));
                bool redfull=pc(r[i])==14-lb,bluefull=pc(b[i])==10+ub;
                if(unk && redfull && bluefull)return false;
                if(redfull||bluefull){
                    while(unk){int j=lo(unk);unk&=unk-1;
                        if(!paint(i,j,redfull,change))return false;
                    }
                }
            }
            // Every red chord can be assigned a detour-free clockwise
            // orientation. A common red neighbour on the opposite arc
            // forces that orientation. Each mixed cut clique has cap 7.
            for(int i=0;i<n;++i){
                U out=0,in=0;
                for(U ts=r[i];ts;ts&=ts-1){
                    int j=lo(ts);U common=r[i]&r[j];
                    U arc=i<j?(low(j)&~low(i+1)):
                                   (all&~low(i+1))|low(j);
                    if(common&arc)in|=bit(j);
                    if(common&~arc)out|=bit(j);
                }
                if(in&out)return false;
                int k=pc(out);
                if(k>7)return false;
                for(int d=1;d<n;++d){
                    int j=i+d;if(j>=n)j-=n;
                    k+=bool(in&bit(j))-bool(out&bit(j));
                    if(k>7)return false;
                }
            }
            if(n!=25)continue;
            // Put ALL possible common red neighbours on one side of
            // each chord. This applies to blue chords as well.
            for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
                int budget=min(mx[i]+mx[j],D-sum+mn[i]+mn[j]);
                int need=3+2*bool(b[i]&bit(j))-budget;
                U poss=all&~(b[i]|b[j]|bit(i)|bit(j));
                U known=r[i]&r[j],a=low(j)&~low(i+1),z=all&~(a|bit(i)|bit(j));
                bool ca=!(known&z)&&pc(poss&a)>=need;
                bool cz=!(known&a)&&pc(poss&z)>=need;
                if(!ca&&!cz)return false;
                if(ca==cz)continue;
                U keep=ca?a:z,empty=ca?z:a;
                for(U ts=empty&r[i];ts;ts&=ts-1)
                    if(!paint(j,lo(ts),true,change))return false;
                for(U ts=empty&r[j];ts;ts&=ts-1)
                    if(!paint(i,lo(ts),true,change))return false;
                if(pc(poss&keep)==need){
                    for(U ts=poss&keep;ts;ts&=ts-1){
                        int w=lo(ts);
                        if(!paint(i,w,false,change)||!paint(j,w,false,change))return false;
                    }
                }
            }
        }
        return true;
    }
};

struct Profile{G root;int c;int sign[16];};
vector<Profile> profiles;
G extend(const G& parent,int at,int sgn){
    G child=parent;child.insert(at);
    bool ch=false;
    int v=child.centre;
    child.paint(v,at,true,ch);
    for(U ts=child.r[v];ts;ts&=ts-1){
        int w=lo(ts);
        int dw=(w-v+child.n)%child.n,da=(at-v+child.n)%child.n;
        if((dw<da)==bool(sgn))child.paint(w,at,true,ch);
    }
    return child;
}
void makeprofiles(){
    for(int mask=0;mask<(1<<14);++mask){
        if(pc(mask)!=7)continue;
        bool ballot=true;
        for(int h=1;h<=14;++h)if(2*pc(mask&low(h))<h)ballot=false;
        if(!ballot)continue;
        for(int c=0;c<=14;++c){
            G g;g.n=15;g.centre=c;bool ch=false;
            for(int i=0;i<15;++i)if(i!=c)g.paint(c,i,false,ch);
            for(int i=0;i<15;++i)for(int j=i+1;j<15;++j)if(i!=c&&j!=c){
                int a=(i-c+15)%15-1,b=(j-c+15)%15-1;
                if(a>b)swap(a,b);
                if(!(mask&bit(a))||(mask&bit(b)))g.paint(i,j,true,ch);
            }
            if(!g.close(8))continue;
            Profile p;p.root=g;p.c=c;
            for(int gap=0;gap<16;++gap){
                p.sign[gap]=-1;
                for(int s=0;s<2;++s){
                    G h=extend(g,gap,s);
                    if(h.close(8)){
                        if(p.sign[gap]!=-1){cerr<<"ambiguous gap\n";exit(2);}
                        p.sign[gap]=s;
                    }
                }
            }
            profiles.push_back(p);
        }
    }
}

using Clock=chrono::steady_clock;
Clock::time_point deadline;
I nodes,fullrows,live[5],unknowns[5],complete[5];
int where;bool timed=false,found=false;
void enumerate(const Profile& p,const G& parent,int used,int usedleft,int first){
    if(timed||found)return;
    ++nodes;
    if((nodes&1023)==0 && Clock::now()>deadline){timed=true;return;}
    if(used==10){
        if(parent.centre!=where){cerr<<"bad placement\n";exit(2);}
        ++fullrows;
        for(int k=0;k<5;++k){
            G h=parent;
            if(!h.close(2*k))continue;
            ++live[k];
            int u=300;
            for(int i=0;i<25;++i)u-=pc((h.r[i]|h.b[i])&~low(i+1));
            unknowns[k]=min(unknowns[k],I(u));
            if(!u){
                ++complete[k];found=true;
                cout<<"MODEL "<<125+k<<" ";
                for(int a=0;a<25;++a)for(int b=a+1;b<25;++b)
                    cout<<bool(h.r[a]&bit(b));
                cout<<endl;return;
            }
        }
        return;
    }
    int want=where-p.c;
    for(int g=first;g<=15;++g){
        int s=p.sign[g];if(s<0)continue;
        bool left=g<=p.c;
        if(left&&usedleft==want)continue;
        if(!left && usedleft!=want)continue;
        if(10-used-1<want-usedleft-left)continue;
        // Already inserted vertices occupy gaps <= g.
        G child=extend(parent,g+used,s);
        // With vertices still missing this only imposes an upper
        // deficit budget, hence covers smaller edge-total branches.
        if(used+1==10 || child.close(8))
            enumerate(p,child,used+1,usedleft+left,g);
        if(timed||found)return;
    }
}
int main(){
    makeprofiles();
    int hist[15]{};
    for(auto &p:profiles)++hist[p.c];
    cout<<"core profiles surviving closure by left-red count:";
    for(int v:hist)cout<<" "<<v;
    cout<<endl;
    deadline=Clock::now()+chrono::seconds(245);
    for(int target:{0,24,1,23,2,22,3,21,4,20,5,19,6,18,7,17,8,16,9,15,10,14,11,13,12}){
        where=target;nodes=fullrows=0;
        fill(live,live+5,0);fill(unknowns,unknowns+5,301);
        for(auto &p:profiles)if(p.c<=where && where-p.c<=10){
            enumerate(p,p.root,0,0,0);
            if(timed||found)break;
        }
        cout<<"centre "<<where+1<<" exhaustive "<<(!timed&&!found)<<" nodes "<<nodes
            <<" full rows tested "<<fullrows<<" viable by total 125..129:";
        for(I x:live)cout<<" "<<x;
        cout<<" minimum uncoloured:";
        for(I x:unknowns)cout<<" "<<(x==301?-1:int(x));
        cout<<endl;
        if(timed||found)break;
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "C++ compiler unavailable"
with TemporaryDirectory() as d:
    path = Path(d)
    (path/"row.cc").write_text(src)
    subprocess.run([compiler,"-std=c++17","-O3","-o",str(path/"row"),str(path/"row.cc")],
                   check=True)
    with subprocess.Popen([str(path/"row")],text=True,stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            print(line.strip(),flush=True)
            if line.startswith("MODEL "):
                _,m,bits=line.split()
                E={e for e,x in zip(combinations(range(25),2),bits,strict=True) if x=="1"}
                mc=sum((a,b) in E and (b,c) in E and (c,d) in E and (a,d) in E
                       for a,b,c,d in combinations(range(25),4))
                ap=sum((a,h) not in E and (b,h) not in E and (b,g) not in E
                       and (c,g) not in E and (c,f) not in E and (d,f) not in E
                       and (d,e) not in E for a,b,c,d,e,f,g,h in combinations(range(25),8))
                print("independent (blue,MC4,AP8)",(300-len(E),mc,ap),
                      "tuple totals 12650 1081575",flush=True)
                assert (300-len(E),mc,ap)==(int(m),0,0)
        assert p.wait()==0
```

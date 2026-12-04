```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from functools import lru_cache
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcountll(x);}
int ix(U x){return __builtin_ctzll(x);}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct G { U r[40]{}, b[40]{}; };
void put(U*r,int i,int j){r[i]|=bit(j);r[j]|=bit(i);}
struct Order {
    int n,seq[40]; U pre[40]{},post[40]{},arc[40][40]{},all=0;
};
Order order(const vector<int>& topo,const vector<int>& cyc){
    Order o{};o.n=topo.size();U passed=0;
    for(int h=0;h<o.n;h++){int v=topo[h];o.seq[h]=v;o.pre[v]=passed;passed|=bit(v);}
    o.all=passed;
    for(int v:topo)o.post[v]=passed&~(o.pre[v]|bit(v));
    for(int h=0;h<o.n;h++){
        U mask=0;int i=cyc[h];
        for(int d=1;d<o.n;d++){
            int j=cyc[(h+d)%o.n];o.arc[i][j]=mask;mask|=bit(j);
        }
    }
    return o;
}
struct Dom {array<int,12> l{},h{};};
int maxlen(const U* bins,U mask){
    for(int t=9;t>=2;t--)if(bins[t]&mask)return t;
    return 1;
}
// All red paths used here must be chains in the supplied partial order.
// Inward and outward parts around an edge have disjoint vertex sets.
bool close(G &g,const Order&o,bool full){
    for(;;){
        U nr[40]{},nb[40]{},row[40][10]{},col[40][10]{};
        unsigned char in1[40][40]{},in2[40][40]{};
        for(int a=o.n-2;a>=0;a--){
            int i=o.seq[a];
            for(int d=a+1;d<o.n;d++){
                int j=o.seq[d];if(!(o.post[i]&bit(j)))continue;
                int p=maxlen(col[j],o.post[i]),q=maxlen(row[i],o.pre[j]);
                in1[i][j]=p;in2[i][j]=q;
                if(g.r[i]&bit(j)){
                    if(max(p,q)>=9)return false;
                    row[i][p+1]|=bit(j);col[j][q+1]|=bit(i);
                }
            }
        }
        fill(&row[0][0],&row[0][0]+400,0);fill(&col[0][0],&col[0][0]+400,0);
        for(int a=0;a<o.n-1;a++){
            int i=o.seq[a];
            for(int d=o.n-1;d>a;d--){
                int j=o.seq[d];if(!(o.post[i]&bit(j)))continue;
                int p=maxlen(row[i],o.post[j]),q=maxlen(col[j],o.pre[i]);
                if(max(p+in1[i][j],q+in2[i][j])>=10){
                    if(g.r[i]&bit(j))return false;
                    put(nb,i,j);
                }
                if(g.r[i]&bit(j)){
                    if(max(p,q)>=9)return false;
                    row[i][1+q]|=bit(j);col[j][1+p]|=bit(i);
                }
            }
        }
        for(int a=0;a<o.n;a++){int i=o.seq[a];g.b[i]|=nb[i];}
        U two[40]{};
        for(int a=0;a<o.n;a++)for(int d=a+1;d<o.n;d++){
            int i=o.seq[a],j=o.seq[d];U cm=g.b[i]&g.b[j];
            if(cm&o.arc[i][j])two[i]|=bit(j);
            if(cm&o.arc[j][i])two[j]|=bit(i);
        }
        for(int a=0;a<o.n;a++){
            int i=o.seq[a]; U bad=0,t=two[i];
            while(t){int j=ix(t);t&=t-1;bad|=two[j]&o.arc[j][i];}
            if(bad&g.b[i])return false;
            bad&=~g.r[i];
            while(bad){int j=ix(bad);bad&=bad-1;put(nr,i,j);}
        }
        int upper=0;
        if(full)for(int i=0;i<40;i++){
            // Degree 27 now requires ALL physical neighbors on one side.
            int cap=27-((g.b[i]&o.pre[i]) && (g.b[i]&o.post[i]));
            U mixed=0;
            for(int j=0;j<40;j++)if((two[i]&bit(j)) && (two[j]&bit(i)))mixed|=bit(j);
            U rr=nr[i]|g.r[i],bb=g.b[i];
            int mx=min(cap,27-pc(mixed&rr));
            if(pc(bb)>mx || pc(bb|mixed)>27)return false;
            U possible=o.all&~(rr|bit(i));
            upper+=min(mx,pc(possible));
            if(pc(bb)==mx)nr[i]|=possible&~bb;
            if(pc(bb|mixed)==27)nr[i]|=possible&~(bb|mixed);
        }
        if(full && upper<992)return false;
        // Symmetrize red conclusions from single-endpoint degree bounds.
        bool changed=false;
        for(int a=0;a<o.n;a++){
            int i=o.seq[a];U t=nr[i]&~g.r[i];
            while(t){int j=ix(t);t&=t-1;if(g.b[j]&bit(i))return false;put(g.r,i,j);changed=true;}
        }
        // Only new RED edges can enable further red-to-blue implications.
        if(!changed)return true;
    }
}
vector<int> topo(const Dom&d){
    vector<int>s;int k=0;
    for(int p=0;p<=28;p++){
        while(k<12&&d.l[k]==p)s.push_back(28+k++);
        if(p<28)s.push_back(p);
    }
    return s;
}
Order jointorder(const Dom&d,int k){
    auto s=topo(d);vector<int> v;
    for(int i=0;i<27;i++)v.push_back(i);
    for(int i=k;i<12;i++)v.push_back(i+28);
    for(int i=0;i<k;i++)v.push_back(i+28);
    v.push_back(27);
    Order o=order(s,v);
    for(int a=0;a<12;a++)for(int j=d.l[a];j<d.h[a];j++){
        o.pre[j]&=~bit(28+a);o.post[28+a]&=~bit(j);
    }
    return o;
}
bool ok(const string&w){
    int n=w.size(),col[27];fill(col,col+n,1);
    for(int i=n-2;i>=0;i--){
        int row=1;
        for(int j=i+1;j<n;j++)if(w[i]>=w[j]){
            int p=1+col[j],q=1+row;if(max(p,q)>=10)return false;
            row=max(row,p);col[j]=max(col[j],q);
        }
    }
    return true;
}
struct Seed {
    G core,single[29];bool good[29]{};
    Seed(const string&w){
        for(int i=0;i<27;i++){
            put(core.b,i,27);
            for(int j=i+1;j<27;j++)if(w[i]>=w[j])put(core.r,i,j);
        }
        for(int p=0;p<=28;p++)if(p<=4||p>=23){
            G &g=single[p];g=core;put(g.r,27,28);
            for(int j=0;j<27;j++)
                if((p<=4&&j<p)||(23<=p&&p<=27&&j>=p))put(g.r,j,28);
            vector<int>s;for(int j=0;j<=28;j++){
                if(j==p)s.push_back(28);if(j<28)s.push_back(j);
            }
            good[p]=close(g,order(s,s),false);
        }
    }
    bool seed(G &g,const Dom&d){
        U cm=bit(28)-1;
        for(int a=0;a<12;a++){
            bool any=false;U rx=cm,bx=cm;
            // Each occupied gap range also transmits the intersection
            // of its singleton implications to the *same* core coloring.
            U cr[28],cb[28];fill(cr,cr+28,cm);fill(cb,cb+28,cm);
            for(int p=d.l[a];p<=d.h[a];p++)if(good[p]){
                any=true;auto &s=single[p];rx&=s.r[28];bx&=s.b[28];
                for(int j=0;j<28;j++){cr[j]&=s.r[j];cb[j]&=s.b[j];}
            }
            if(!any)return false;
            for(int j=0;j<28;j++){g.r[j]|=cr[j];g.b[j]|=cb[j];}
            while(rx){int j=ix(rx);rx&=rx-1;put(g.r,j,28+a);}
            while(bx){int j=ix(bx);bx&=bx-1;put(g.b,j,28+a);}
        }
        for(int i=0;i<40;i++)if(g.r[i]&g.b[i])return false;
        return true;
    }
};
Dom initial(int k,int e){
    Dom d;for(int a=0;a<12;a++){
        d.l[a]=a<k?0:a<k+e?23:28;
        d.h[a]=a<k?4:a<k+e?27:28;
    }
    return d;
}
bool old(int z,int k){
    if(z<=28 || (z==39&&k==0))return true;
    return (z==39&&k>=11)||(z==38&&k>=10)||(z==37&&k>=9)||(z==36&&k==9);
}
using Cell=pair<int,int>;
struct Word{string w;vector<Cell> left;};
double deadline;long long nodes=0,nodebound=0;G wit;vector<int> ws;
int dfs(Seed&s,G g,Dom d,int k){
    if(++nodes>nodebound||now()>deadline)return -1;
    auto o=jointorder(d,k);
    if(!s.seed(g,d)||!close(g,o,true))return 0;
    // Split a median outsider first to propagate its interval bound
    // through all other ordered outsiders in the same run.
    int best=-1,score=0;
    for(int a=0;a<12;a++)if(d.h[a]>d.l[a]){
        int left=0,right=0;
        for(int b=0;b<12;b++)if(d.l[b]==d.l[a]&&d.h[b]==d.h[a]){
            left+=b<=a;right+=b>=a;
        }
        int sc=(d.h[a]-d.l[a])*min(left,right);
        if(sc>score){score=sc;best=a;}
    }
    if(best>=0){
        int mid=(d.h[best]+d.l[best])/2;
        Dom one=d,two=d;
        for(int a=0;a<=best;a++)one.h[a]=min(one.h[a],mid);
        for(int a=best;a<12;a++)two.l[a]=max(two.l[a],mid+1);
        for(auto *q:{&one,&two}){
            bool good=true;for(int a=0;a<12;a++)if(q->l[a]>q->h[a])good=false;
            if(good){int v=dfs(s,g,*q,k);if(v)return v;}
        }
        return 0;
    }
    int x=-1,y=-1,bv=99;
    for(int i=0;i<40;i++){
        U free=o.all&~(g.r[i]|g.b[i]|bit(i));
        if(free&&pc(free)<bv){bv=pc(free);x=i;y=ix(free);}
    }
    if(x<0){wit=g;ws=topo(d);return 1;}
    for(int color:{1,0}){
        G h=g;put(color?h.b:h.r,x,y);int v=dfs(s,h,d,k);if(v)return v;
    }
    return 0;
}
int main(){
    double start=now();deadline=start+256;
    string d=string(9,'0')+string(9,'1');vector<string> lang;
    do{
        int bal=0;bool dy=true;for(char x:d){bal+=x=='0'?1:-1;dy&=bal>=0;}
        if(dy&&ok(d))lang.push_back(d);
    }while(next_permutation(d.begin(),d.end()));
    if(lang.size()!=46)return 2;
    vector<string> all;
    for(auto &ab:lang)for(auto &bc:lang){
        vector<int>a(10),cc(10);int j=0;
        for(char h:ab)if(h=='0')a[j]++;else j++;
        j=0;for(char h:bc)if(h=='1')cc[j]++;else j++;
        string w;for(j=0;j<=9;j++){
            w+=string(a[j],'0')+string(cc[j],'2');if(j<9)w+='1';
        }
        if(!ok(w)||w.rfind('0')>w.find('2'))return 3;
        all.push_back(w);
    }
    // A prior independent exact search already excluded this word at
    // both exterior cuts. Do not spend the remaining budget re-solving it.
    string block=string(9,'0')+string(9,'1')+string(9,'2');
    int exhausted=1,screened=0,rcells=0,tests=0;vector<Word> pending;
    map<int,int> hist;map<Cell,int> survive;
    for(auto &w:all){
        if(w==block)continue;
        if(now()>start+175)break;
        Seed s(w);Word job{w,{}};
        for(int k=0;k<=12;k++)for(int e=0;k+e<=12;e++){
            int z=27+k+e;if(old(z,k))continue;
            Dom d=initial(k,e);G g=s.core;tests++;
            if(s.seed(g,d)&&close(g,jointorder(d,k),true)){
                job.left.emplace_back(k,e);survive[{z,k}]++;
            }else rcells++;
        }
        screened++;hist[job.left.size()]++;
        if(job.left.empty())exhausted++;else pending.push_back(job);
    }
    cout<<"cut0 root: screened words "<<screened<<" newly rejected (word,z,k) "<<rcells
        <<" of "<<tests<<" prior block separately 1; residual-count histogram";
    for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;cout<<" seconds "<<now()-start<<endl;
    cout<<"root remaining cells by (z,k):";for(auto [q,n]:survive)cout<<" "<<q.first<<","<<q.second<<":"<<n;
    cout<<endl;
    sort(pending.begin(),pending.end(),[](auto&a,auto&b){
        if(a.left.size()!=b.left.size())return a.left.size()<b.left.size();return a.w>b.w;
    });
    int node_limits=0,finished=0,additional=0,visited=0;
    for(auto&q:pending){
        if(now()>deadline)break;
        Seed s(q.w);bool solved=true;
        // A limit is never an exclusion. Continue other cells/words even
        // after a difficult cell so exclusions are disjoint and countable.
        for(auto [k,e]:q.left){
            if(now()>deadline){solved=false;break;}
            nodes=0;nodebound=130;visited++;
            int v=dfs(s,s.core,initial(k,e),k);
            if(v>0){
                cout<<"BLUE";for(int u:ws){U mask=0;for(int j=0;j<40;j++)if(wit.b[u]&bit(ws[j]))mask|=bit(j);cout<<" "<<mask;}
                cout<<endl;return 0;
            }
            if(v<0){node_limits++;solved=false;}else additional++;
        }
        if(solved){finished++;exhausted++;}
    }
    cout<<"DFS extra cell exclusions "<<additional<<" limit stops "<<node_limits<<" attempted "<<visited
        <<" previously nonempty words finished "<<finished<<endl;
    cout<<"certified whole word-cuts incl reflections "<<21004+2*exhausted
        <<" remaining "<<4232-2*exhausted<<" not root-screened cut0 representatives "<<2115-screened
        <<" elapsed "<<now()-start<<endl;
}
'''
with TemporaryDirectory() as td:
    p=Path(td)/"test.cpp"
    p.write_text(src)
    exe=p.with_suffix("")
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(p),"-o",str(exe)],check=True)
    res=subprocess.run([str(exe)],text=True,capture_output=True,check=True)
    print(res.stdout,end="")
    for line in res.stdout.splitlines():
        if not line.startswith("BLUE "): continue
        m=list(map(int,line.split()[1:]))
        def blue(i,j): return m[i]>>j&1
        assert len(m)==40 and all(blue(i,j)==blue(j,i) for i,j in combinations(range(40),2))
        @lru_cache(None)
        def red(i,j,t,d):
            if blue(i,j): return 0
            if t==2: return 1
            if d==0: return sum(red(q,j,t-1,1) for q in range(i+1,j))
            return sum(red(i,q,t-1,0) for q in range(i+1,j))
        I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
        C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
        print("independent (I,R,C)",(I,R,C))
        assert (I,R,C)==(0,0,0)
```

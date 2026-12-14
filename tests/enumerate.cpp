// Free trees by the unique centroid or unordered pair of centroid halves.
// Compile with c++ -O3 -std=c++17 enumerate.cpp -o enumerate
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=22;
struct Shape{int size; vector<int> children;};
vector<Shape> shapes;
int start_at[N+2]; // first id of this order
// Enumerate multisets in nondecreasing id order, recursively.
template<class Visit> void multisets(int left,int lo,int hi,vector<int>& list,Visit& visit){
    if(left==0){visit(list); return;}
    for(int id=lo;id<hi && shapes[id].size<=left;id++){
        int cost=shapes[id].size;
        list.push_back(id);
        multisets(left-cost,id,hi,list,visit);
        list.pop_back();
    }
}
int n,used,parent_id[N],target[N],target_A;
long long count_trees, ties[N],ties_A,violations,nonpath_ties;
void graft(int id,int up){
    int v=used++; parent_id[v]=up;
    for(int child:shapes[id].children)graft(child,v);
}
void require(bool value,const string& msg){
    if(!value) throw runtime_error(msg);
}
void evaluate(){
    if(used!=n) throw runtime_error("wrong number of vertices");
    // Parent precedes child. Compute actual distances for each new vertex.
    int dist[N][N],tau[N]={},degree[N]={};
    for(int i=0;i<n;++i){
        dist[i][i]=0;
        if(i){
            int u=parent_id[i]; ++degree[u]; ++degree[i];
            for(int j=0;j<i;j++){
                int d=1+dist[u][j];
                dist[i][j]=dist[j][i]=d;
                tau[i]+=d; tau[j]+=d;
            }
        }
    }
    int s[N]; fill(s,s+n,1);
    for(int i=n-1;i>0;--i){
        int u=parent_id[i]; s[u]+=s[i];
        if(tau[i]-tau[u]!=n-2*s[i])throw runtime_error("reroot check");
    }
    bool path=*max_element(degree,degree+n)<=2;
    ++count_trees;
    sort(tau,tau+n);
    int A=0,partial=0,from_D=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)A+=tau[i]-tau[j];
    for(int k=1;k<=n/2;k++){
        partial+=tau[n-k]-tau[k-1];
        from_D+=(2*k==n?1:2)*partial;
        if(partial>target[k]) ++violations;
        if(partial==target[k]) ++ties[k];
        if(path && partial!=target[k])throw runtime_error("path formula");
    }
    if(A!=from_D) throw runtime_error("pairwise variation check");
    if(A==target_A) ++ties_A;
    if((A==target_A)!=path || (n>=4&&!path&&tau[n-1]+tau[n-2]-tau[0]-tau[1]==target[2]))++nonpath_ties;
    if(A>target_A) ++violations;
    if(violations || nonpath_ties){
        cerr<<"Check tree n="<<n<<" with parent ids:";
        for(int i=1;i<n;i++)cerr<<" "<<parent_id[i];
        cerr<<"\n";throw runtime_error("failed comparison");
    }
}
// Independent checks on order counts via the classical generating functions
// R=x*product (1-x^j)^(-R_j) and U=R-(R^2-R(x^2))/2.
long long rooted[N+1]={0,1};
long long expected(int size){
    for(int i=2;i<=size;++i){
        long long val=0;
        for(int j=1;j<i;j++)for(int d=1;d<=j;d++)if(j%d==0)
            val+=d*rooted[d]*rooted[i-j];
        rooted[i]=val/(i-1);
    }
    long long twice=0;
    for(int j=1;j<size;j++)twice+=rooted[j]*rooted[size-j];
    if(size%2==0) twice-=rooted[size/2];
    return rooted[size]-twice/2;
}
int main(int argc,char**argv){
    int limit=argc==2?stoi(argv[1]):N;
    require(limit>=2&&limit<=N,"choose an order between 2 and 22");
    vector<int> list;
    for(int r=1;r<=limit/2;r++){
        start_at[r]=int(shapes.size());
        auto add=[&](const vector<int>& a){shapes.push_back({r,a});};
        multisets(r-1,0,start_at[r],list,add);
    }
    start_at[limit/2+1]=int(shapes.size());
    long long trees=0,tests=0;
    cout<<"n,trees,D_comparisons,violations,A_max,A_maximizers,D_maximizers_by_k\n";
    for(n=2;n<=limit;n++){
        count_trees=ties_A=violations=nonpath_ties=0;
        fill(ties,ties+N,0);
        target_A=0;
        for(int k=1;k<=n/2;k++){
            target[k]=(n*k*(n-k)-k*((n-k)%2)-(n-k)*(k%2))/4;
            target_A+=(2*k==n?1:2)*target[k];
        }
        auto unique_centroid=[&](const vector<int>& a){
            parent_id[0]=-1; used=1;
            for(int id:a)graft(id,0);
            evaluate();
        };
        multisets(n-1,0,start_at[(n-1)/2+1],list,unique_centroid);
        if(n%2==0){
            int end=start_at[n/2+1];
            for(int a=start_at[n/2];a<end;a++)for(int b=a;b<end;b++){
                used=0; graft(a,-1); graft(b,0); evaluate();
            }
        }
        require(count_trees==expected(n),"free tree count");
        require(ties_A==1,"unique path");
        trees+=count_trees; tests+=count_trees*(n/2);
        cout<<n<<","<<count_trees<<","<<count_trees*(n/2)<<","<<violations<<","<<target_A<<","<<ties_A<<",";
        for(int i=1;i<=n/2;i++)cout<<(i>1?" ":"")<<ties[i];
        cout<<endl;
    }
    cerr<<"PASS  trees="<<trees<<"   D comparisons="<<tests<<"\n";
}

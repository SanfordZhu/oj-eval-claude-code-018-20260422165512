/**
 * @file evaluation.cpp
 * @brief Expression evaluation implementation for the Scheme interpreter
 * @author luke36
 *
 * This file implements evaluation methods for all expression types in the Scheme
 * interpreter. Functions are organized according to ExprType enumeration order
 * from Def.hpp for consistency and maintainability.
 */

#include "value.hpp"
#include "expr.hpp"
#include "RE.hpp"
#include "syntax.hpp"
#include <cstring>
#include <vector>
#include <map>
#include <climits>

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

Value Fixnum::eval(Assoc &e) { // evaluation of a fixnum
    return IntegerV(n);
}

Value RationalNum::eval(Assoc &e) { // evaluation of a rational number
    return RationalV(numerator, denominator);
}

Value StringExpr::eval(Assoc &e) { // evaluation of a string
    return StringV(s);
}

Value True::eval(Assoc &e) { // evaluation of #t
    return BooleanV(true);
}

Value False::eval(Assoc &e) { // evaluation of #f
    return BooleanV(false);
}

Value MakeVoid::eval(Assoc &e) { // (void)
    return VoidV();
}

Value Exit::eval(Assoc &e) { // (exit)
    return TerminateV();
}

Value Unary::eval(Assoc &e) { // evaluation of single-operator primitive
    return evalRator(rand->eval(e));
}

Value Binary::eval(Assoc &e) { // evaluation of two-operators primitive
    return evalRator(rand1->eval(e), rand2->eval(e));
}

Value Variadic::eval(Assoc &e) { // evaluation of multi-operator primitive
    std::vector<Value> args;
    args.reserve(rands.size());
    for (auto &ex : rands) args.push_back(ex->eval(e));
    return evalRator(args);
}

Value Var::eval(Assoc &e) { // evaluation of variable
    Value matched_value = find(x, e);
    if (matched_value.get() == nullptr) {
        if (primitives.count(x)) {
            static std::map<ExprType, std::pair<Expr, std::vector<std::string>>> primitive_map = {
                {E_VOID,     {Expr(new MakeVoid()), {}}},
                {E_EXIT,     {Expr(new Exit()), {}}},
                {E_BOOLQ,    {Expr(new IsBoolean(Expr(new Var("parm")))), {"parm"}}},
                {E_INTQ,     {Expr(new IsFixnum(Expr(new Var("parm")))), {"parm"}}},
                {E_NULLQ,    {Expr(new IsNull(Expr(new Var("parm")))), {"parm"}}},
                {E_PAIRQ,    {Expr(new IsPair(Expr(new Var("parm")))), {"parm"}}},
                {E_PROCQ,    {Expr(new IsProcedure(Expr(new Var("parm")))), {"parm"}}},
                {E_SYMBOLQ,  {Expr(new IsSymbol(Expr(new Var("parm")))), {"parm"}}},
                {E_STRINGQ,  {Expr(new IsString(Expr(new Var("parm")))), {"parm"}}},
                {E_DISPLAY,  {Expr(new Display(Expr(new Var("parm")))), {"parm"}}},
                {E_PLUS,     {Expr(new PlusVar({})),  {}}},
                {E_MINUS,    {Expr(new MinusVar({})), {}}},
                {E_MUL,      {Expr(new MultVar({})),  {}}},
                {E_DIV,      {Expr(new DivVar({})),   {}}},
                {E_MODULO,   {Expr(new Modulo(Expr(new Var("parm1")), Expr(new Var("parm2")))), {"parm1","parm2"}}},
                {E_EXPT,     {Expr(new Expt(Expr(new Var("parm1")), Expr(new Var("parm2")))), {"parm1","parm2"}}},
                {E_EQQ,      {Expr(new EqualVar({})), {}}},
            };
            auto it = primitive_map.find(primitives[x]);
            if (it != primitive_map.end()) {
                return ProcedureV(it->second.second, it->second.first, e);
            }
        }
    }
    return matched_value;
}

static Value addNumeric(const Value &a, const Value &b) {
    if (a->v_type == V_INT && b->v_type == V_INT) {
        int x = dynamic_cast<Integer*>(a.get())->n;
        int y = dynamic_cast<Integer*>(b.get())->n;
        return IntegerV(x + y);
    }
    int n1, d1, n2, d2;
    if (a->v_type == V_INT) { n1 = dynamic_cast<Integer*>(a.get())->n; d1 = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); n1 = r->numerator; d1 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    if (b->v_type == V_INT) { n2 = dynamic_cast<Integer*>(b.get())->n; d2 = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); n2 = r->numerator; d2 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    return RationalV(n1*d2 + n2*d1, d1*d2);
}

static Value subNumeric(const Value &a, const Value &b) {
    if (a->v_type == V_INT && b->v_type == V_INT) {
        int x = dynamic_cast<Integer*>(a.get())->n;
        int y = dynamic_cast<Integer*>(b.get())->n;
        return IntegerV(x - y);
    }
    int n1, d1, n2, d2;
    if (a->v_type == V_INT) { n1 = dynamic_cast<Integer*>(a.get())->n; d1 = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); n1 = r->numerator; d1 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    if (b->v_type == V_INT) { n2 = dynamic_cast<Integer*>(b.get())->n; d2 = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); n2 = r->numerator; d2 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    return RationalV(n1*d2 - n2*d1, d1*d2);
}

static Value mulNumeric(const Value &a, const Value &b) {
    if (a->v_type == V_INT && b->v_type == V_INT) {
        int x = dynamic_cast<Integer*>(a.get())->n;
        int y = dynamic_cast<Integer*>(b.get())->n;
        return IntegerV(x * y);
    }
    int n1, d1, n2, d2;
    if (a->v_type == V_INT) { n1 = dynamic_cast<Integer*>(a.get())->n; d1 = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); n1 = r->numerator; d1 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    if (b->v_type == V_INT) { n2 = dynamic_cast<Integer*>(b.get())->n; d2 = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); n2 = r->numerator; d2 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    return RationalV(n1*n2, d1*d2);
}

static Value divNumeric(const Value &a, const Value &b) {
    int n1, d1, n2, d2;
    if (a->v_type == V_INT) { n1 = dynamic_cast<Integer*>(a.get())->n; d1 = 1; }
    else if (a->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(a.get()); n1 = r->numerator; d1 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    if (b->v_type == V_INT) { n2 = dynamic_cast<Integer*>(b.get())->n; d2 = 1; }
    else if (b->v_type == V_RATIONAL) { auto r = dynamic_cast<Rational*>(b.get()); n2 = r->numerator; d2 = r->denominator; }
    else throw RuntimeError("Wrong typename");
    if (n2 == 0) throw RuntimeError("Division by zero");
    return RationalV(n1*d2, d1*n2);
}

Value Plus::evalRator(const Value &rand1, const Value &rand2) { // +
    return addNumeric(rand1, rand2);
}

Value Minus::evalRator(const Value &rand1, const Value &rand2) { // -
    return subNumeric(rand1, rand2);
}

Value Mult::evalRator(const Value &rand1, const Value &rand2) { // *
    return mulNumeric(rand1, rand2);
}

Value Div::evalRator(const Value &rand1, const Value &rand2) { // /
    return divNumeric(rand1, rand2);
}

Value Modulo::evalRator(const Value &rand1, const Value &rand2) { // modulo
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int dividend = dynamic_cast<Integer*>(rand1.get())->n;
        int divisor = dynamic_cast<Integer*>(rand2.get())->n;
        if (divisor == 0) {
            throw(RuntimeError("Division by zero"));
        }
        return IntegerV(dividend % divisor);
    }
    throw(RuntimeError("modulo is only defined for integers"));
}

Value PlusVar::evalRator(const std::vector<Value> &args) { // + with multiple args
    if (args.empty()) return IntegerV(0);
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = addNumeric(acc, args[i]);
    return acc;
}

Value MinusVar::evalRator(const std::vector<Value> &args) { // - with multiple args
    if (args.empty()) throw RuntimeError("Wrong number of arguments for -");
    if (args.size() == 1) {
        if (args[0]->v_type == V_INT) return IntegerV(-dynamic_cast<Integer*>(args[0].get())->n);
        auto r = dynamic_cast<Rational*>(args[0].get());
        return RationalV(-r->numerator, r->denominator);
    }
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = subNumeric(acc, args[i]);
    return acc;
}

Value MultVar::evalRator(const std::vector<Value> &args) { // * with multiple args
    if (args.empty()) return IntegerV(1);
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = mulNumeric(acc, args[i]);
    return acc;
}

Value DivVar::evalRator(const std::vector<Value> &args) { // / with multiple args
    if (args.empty()) throw RuntimeError("Wrong number of arguments for /");
    if (args.size() == 1) {
        return divNumeric(IntegerV(1), args[0]);
    }
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = divNumeric(acc, args[i]);
    return acc;
}

Value Expt::evalRator(const Value &rand1, const Value &rand2) { // expt
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int base = dynamic_cast<Integer*>(rand1.get())->n;
        int exponent = dynamic_cast<Integer*>(rand2.get())->n;

        if (exponent < 0) {
            throw(RuntimeError("Negative exponent not supported for integers"));
        }
        if (base == 0 && exponent == 0) {
            throw(RuntimeError("0^0 is undefined"));
        }

        long long result = 1;
        long long b = base;
        int exp = exponent;

        while (exp > 0) {
            if (exp % 2 == 1) {
                result *= b;
                if (result > INT_MAX || result < INT_MIN) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            b *= b;
            if (b > INT_MAX || b < INT_MIN) {
                if (exp > 1) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            exp /= 2;
        }

        return IntegerV((int)result);
    }
    throw(RuntimeError("Wrong typename"));
}

int compareNumericValues(const Value &v1, const Value &v2) {
    if (v1->v_type == V_INT && v2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        return (n1 < n2) ? -1 : (n1 > n2) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        int left = r1->numerator;
        int right = n2 * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_INT && v2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = n1 * r2->denominator;
        int right = r2->numerator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = r1->numerator * r2->denominator;
        int right = r2->numerator * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    throw RuntimeError("Wrong typename in numeric comparison");
}

Value Less::evalRator(const Value &rand1, const Value &rand2) { // <
    return BooleanV(compareNumericValues(rand1, rand2) < 0);
}

Value LessEq::evalRator(const Value &rand1, const Value &rand2) { // <=
    return BooleanV(compareNumericValues(rand1, rand2) <= 0);
}

Value Equal::evalRator(const Value &rand1, const Value &rand2) { // =
    return BooleanV(compareNumericValues(rand1, rand2) == 0);
}

Value GreaterEq::evalRator(const Value &rand1, const Value &rand2) { // >=
    return BooleanV(compareNumericValues(rand1, rand2) >= 0);
}

Value Greater::evalRator(const Value &rand1, const Value &rand2) { // >
    return BooleanV(compareNumericValues(rand1, rand2) > 0);
}

Value LessVar::evalRator(const std::vector<Value> &args) { // < with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) < 0)) return BooleanV(false);
    return BooleanV(true);
}

Value LessEqVar::evalRator(const std::vector<Value> &args) { // <= with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) <= 0)) return BooleanV(false);
    return BooleanV(true);
}

Value EqualVar::evalRator(const std::vector<Value> &args) { // = with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) == 0)) return BooleanV(false);
    return BooleanV(true);
}

Value GreaterEqVar::evalRator(const std::vector<Value> &args) { // >= with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) >= 0)) return BooleanV(false);
    return BooleanV(true);
}

Value GreaterVar::evalRator(const std::vector<Value> &args) { // > with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) > 0)) return BooleanV(false);
    return BooleanV(true);
}

Value Cons::evalRator(const Value &rand1, const Value &rand2) { // cons
    return PairV(rand1, rand2);
}

Value ListFunc::evalRator(const std::vector<Value> &args) { // list function
    Value tail = NullV();
    for (int i = (int)args.size()-1; i >= 0; --i) tail = PairV(args[i], tail);
    return tail;
}

Value IsList::evalRator(const Value &rand) { // list?
    if (rand->v_type == V_NULL) return BooleanV(true);
    if (rand->v_type != V_PAIR) return BooleanV(false);
    Value cur = rand;
    while (cur->v_type == V_PAIR) {
        cur = dynamic_cast<Pair*>(cur.get())->cdr;
    }
    return BooleanV(cur->v_type == V_NULL);
}

Value Car::evalRator(const Value &rand) { // car
    if (rand->v_type != V_PAIR) throw RuntimeError("car on non-pair");
    return dynamic_cast<Pair*>(rand.get())->car;
}

Value Cdr::evalRator(const Value &rand) { // cdr
    if (rand->v_type != V_PAIR) throw RuntimeError("cdr on non-pair");
    return dynamic_cast<Pair*>(rand.get())->cdr;
}

Value SetCar::evalRator(const Value &rand1, const Value &rand2) { // set-car!
    if (rand1->v_type != V_PAIR) throw RuntimeError("set-car! on non-pair");
    dynamic_cast<Pair*>(rand1.get())->car = rand2;
    return VoidV();
}

Value SetCdr::evalRator(const Value &rand1, const Value &rand2) { // set-cdr!
    if (rand1->v_type != V_PAIR) throw RuntimeError("set-cdr! on non-pair");
    dynamic_cast<Pair*>(rand1.get())->cdr = rand2;
    return VoidV();
}

Value IsEq::evalRator(const Value &rand1, const Value &rand2) { // eq?
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        return BooleanV((dynamic_cast<Integer*>(rand1.get())->n) == (dynamic_cast<Integer*>(rand2.get())->n));
    }
    else if (rand1->v_type == V_BOOL && rand2->v_type == V_BOOL) {
        return BooleanV((dynamic_cast<Boolean*>(rand1.get())->b) == (dynamic_cast<Boolean*>(rand2.get())->b));
    }
    else if (rand1->v_type == V_SYM && rand2->v_type == V_SYM) {
        return BooleanV((dynamic_cast<Symbol*>(rand1.get())->s) == (dynamic_cast<Symbol*>(rand2.get())->s));
    }
    else if ((rand1->v_type == V_NULL && rand2->v_type == V_NULL) ||
             (rand1->v_type == V_VOID && rand2->v_type == V_VOID)) {
        return BooleanV(true);
    } else {
        return BooleanV(rand1.get() == rand2.get());
    }
}

Value IsBoolean::evalRator(const Value &rand) { // boolean?
    return BooleanV(rand->v_type == V_BOOL);
}

Value IsFixnum::evalRator(const Value &rand) { // number?
    return BooleanV(rand->v_type == V_INT);
}

Value IsNull::evalRator(const Value &rand) { // null?
    return BooleanV(rand->v_type == V_NULL);
}

Value IsPair::evalRator(const Value &rand) { // pair?
    return BooleanV(rand->v_type == V_PAIR);
}

Value IsProcedure::evalRator(const Value &rand) { // procedure?
    return BooleanV(rand->v_type == V_PROC);
}

Value IsSymbol::evalRator(const Value &rand) { // symbol?
    return BooleanV(rand->v_type == V_SYM);
}

Value IsString::evalRator(const Value &rand) { // string?
    return BooleanV(rand->v_type == V_STRING);
}

Value Begin::eval(Assoc &e) {
    if (es.empty()) return VoidV();
    Value last = VoidV();
    for (auto &ex : es) last = ex->eval(e);
    return last;
}

static Value quoteToValue(const Syntax &s);

static Value buildQuotedList(const std::vector<Syntax> &xs) {
    int dotIndex = -1;
    for (int i = 0; i < (int)xs.size(); ++i) {
        auto sym = dynamic_cast<SymbolSyntax*>(xs[i].get());
        if (sym && sym->s == ".") {
            if (dotIndex != -1) throw RuntimeError("Invalid dotted list");
            dotIndex = i;
        }
    }
    if (dotIndex == -1) {
        Value tail = NullV();
        for (int i = (int)xs.size()-1; i >= 0; --i) tail = PairV(quoteToValue(xs[i]), tail);
        return tail;
    }
    if (dotIndex == 0 || dotIndex == (int)xs.size()-1) throw RuntimeError("Invalid dotted list");
    if (dotIndex + 2 != (int)xs.size()) throw RuntimeError("Invalid dotted list");
    Value tail = quoteToValue(xs[dotIndex+1]);
    for (int i = dotIndex-1; i >= 0; --i) tail = PairV(quoteToValue(xs[i]), tail);
    return tail;
}

static Value quoteToValue(const Syntax &s) {
    if (auto num = dynamic_cast<Number*>(s.get())) return IntegerV(num->n);
    if (auto rat = dynamic_cast<RationalSyntax*>(s.get())) return RationalV(rat->numerator, rat->denominator);
    if (dynamic_cast<TrueSyntax*>(s.get())) return BooleanV(true);
    if (dynamic_cast<FalseSyntax*>(s.get())) return BooleanV(false);
    if (auto str = dynamic_cast<StringSyntax*>(s.get())) return StringV(str->s);
    if (auto sym = dynamic_cast<SymbolSyntax*>(s.get())) return SymbolV(sym->s);
    if (auto lst = dynamic_cast<List*>(s.get())) return buildQuotedList(lst->stxs);
    throw RuntimeError("Unknown quoted syntax");
}

Value Quote::eval(Assoc& e) {
    return quoteToValue(s);
}

static bool isFalse(Value v) {
    return v->v_type == V_BOOL && !dynamic_cast<Boolean*>(v.get())->b;
}

Value AndVar::eval(Assoc &e) { // and with short-circuit evaluation
    if (rands.empty()) return BooleanV(true);
    Value last = BooleanV(true);
    for (auto &ex : rands) {
        last = ex->eval(e);
        if (isFalse(last)) return BooleanV(false);
    }
    return last;
}

Value OrVar::eval(Assoc &e) { // or with short-circuit evaluation
    if (rands.empty()) return BooleanV(false);
    for (auto &ex : rands) {
        Value v = ex->eval(e);
        if (!isFalse(v)) return v;
    }
    return BooleanV(false);
}

Value Not::evalRator(const Value &rand) { // not
    return BooleanV(isFalse(rand));
}

Value If::eval(Assoc &e) {
    Value c = cond->eval(e);
    if (!isFalse(c)) return conseq->eval(e);
    return alter->eval(e);
}

Value Cond::eval(Assoc &env) {
    for (auto &cl : clauses) {
        if (cl.empty()) continue;
        if (auto v = dynamic_cast<Var*>(cl[0].get()); v && v->x == "else") {
            if (cl.size() == 1) return VoidV();
            Value last = VoidV();
            for (size_t i = 1; i < cl.size(); ++i) last = cl[i]->eval(env);
            return last;
        }
        Value pred = cl[0]->eval(env);
        if (!isFalse(pred)) {
            if (cl.size() == 1) return pred;
            Value last = VoidV();
            for (size_t i = 1; i < cl.size(); ++i) last = cl[i]->eval(env);
            return last;
        }
    }
    return VoidV();
}

Value Lambda::eval(Assoc &env) {
    return ProcedureV(x, e, env);
}

Value Apply::eval(Assoc &e) {
    Value r = rator->eval(e);
    if (r->v_type != V_PROC) {throw RuntimeError("Attempt to apply a non-procedure");}
    Procedure* clos_ptr = dynamic_cast<Procedure*>(r.get());
    if (auto varNode = dynamic_cast<Variadic*>(clos_ptr->e.get())) {
        ExprType t = clos_ptr->e->e_type;
        Expr newExpr(nullptr);
        switch (t) {
            case E_PLUS: newExpr = Expr(new PlusVar(rand)); break;
            case E_MINUS: newExpr = Expr(new MinusVar(rand)); break;
            case E_MUL: newExpr = Expr(new MultVar(rand)); break;
            case E_DIV: newExpr = Expr(new DivVar(rand)); break;
            case E_EQQ: newExpr = Expr(new EqualVar(rand)); break;
            default: newExpr = clos_ptr->e; break;
        }
        return newExpr->eval(e);
    }
    std::vector<Value> args;
    args.reserve(rand.size());
    for (auto &ex : rand) args.push_back(ex->eval(e));
    if (args.size() != clos_ptr->parameters.size()) throw RuntimeError("Wrong number of arguments");
    Assoc param_env = clos_ptr->env;
    for (size_t i = 0; i < clos_ptr->parameters.size(); ++i) {
        param_env = extend(clos_ptr->parameters[i], args[i], param_env);
    }
    return clos_ptr->e->eval(param_env);
}

Value Define::eval(Assoc &env) {
    if (primitives.count(var) || reserved_words.count(var)) throw RuntimeError("define on reserved name");
    Assoc tmp_env = extend(var, Value(nullptr), env);
    Value val = e->eval(tmp_env);
    modify(var, val, tmp_env);
    env = tmp_env;
    return SymbolV(var);
}

Value Let::eval(Assoc &env) {
    Assoc local = env;
    for (auto &b : bind) {
        Value v = b.second->eval(env);
        local = extend(b.first, v, local);
    }
    return body->eval(local);
}

Value Letrec::eval(Assoc &env) {
    Assoc env1 = env;
    for (auto &b : bind) env1 = extend(b.first, Value(nullptr), env1);
    for (auto &b : bind) {
        Value v = b.second->eval(env1);
        modify(b.first, v, env1);
    }
    return body->eval(env1);
}

Value Set::eval(Assoc &env) {
    Value cur = find(var, env);
    if (cur.get() == nullptr) throw RuntimeError("set! on undefined variable");
    Value v = e->eval(env);
    modify(var, v, env);
    return VoidV();
}

Value Display::evalRator(const Value &rand) { // display function
    if (rand->v_type == V_STRING) {
        String* str_ptr = dynamic_cast<String*>(rand.get());
        std::cout << str_ptr->s;
    } else {
        rand->show(std::cout);
    }

    return VoidV();
}

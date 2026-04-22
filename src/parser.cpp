/**
 * @file parser.cpp
 * @brief Parsing implementation for Scheme syntax tree to expression tree conversion
 * 
 * This file implements the parsing logic that converts syntax trees into
 * expression trees that can be evaluated.
 * primitive operations, and function applications.
 */

#include "RE.hpp"
#include "Def.hpp"
#include "syntax.hpp"
#include "value.hpp"
#include "expr.hpp"
#include <map>
#include <string>
#include <iostream>

#define mp make_pair
using std::string;
using std::vector;
using std::pair;

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

Expr Syntax::parse(Assoc &env) {
    throw RuntimeError("Unimplemented parse method");
}

Expr Number::parse(Assoc &env) {
    return Expr(new Fixnum(n));
}

Expr RationalSyntax::parse(Assoc &env) {
    return Expr(new RationalNum(numerator, denominator));
}

Expr SymbolSyntax::parse(Assoc &env) {
    return Expr(new Var(s));
}

Expr StringSyntax::parse(Assoc &env) {
    return Expr(new StringExpr(s));
}

Expr TrueSyntax::parse(Assoc &env) {
    return Expr(new True());
}

Expr FalseSyntax::parse(Assoc &env) {
    return Expr(new False());
}

static vector<Expr> parseParams(vector<Syntax> &stxs, size_t start, Assoc &env) {
    vector<Expr> params;
    for (size_t i = start; i < stxs.size(); ++i) params.push_back(stxs[i].parse(env));
    return params;
}

Expr List::parse(Assoc &env) {
    if (stxs.empty()) {
        return Expr(new Quote(Syntax(new List())));
    }

    SymbolSyntax *id = dynamic_cast<SymbolSyntax*>(stxs[0].get());
    if (id == nullptr) {
        Expr rator = stxs[0].parse(env);
        vector<Expr> args = parseParams(stxs, 1, env);
        return Expr(new Apply(rator, args));
    } else {
        string op = id->s;
        if (find(op, env).get() != nullptr) {
            vector<Expr> args = parseParams(stxs, 1, env);
            return Expr(new Apply(Expr(new Var(op)), args));
        }
        if (primitives.count(op) != 0) {
            vector<Expr> parameters = parseParams(stxs, 1, env);
            ExprType op_type = primitives[op];
            switch (op_type) {
                case E_PLUS:
                    if (parameters.size() == 2) return Expr(new Plus(parameters[0], parameters[1]));
                    return Expr(new PlusVar(parameters));
                case E_MINUS:
                    if (parameters.size() == 2) return Expr(new Minus(parameters[0], parameters[1]));
                    return Expr(new MinusVar(parameters));
                case E_MUL:
                    if (parameters.size() == 2) return Expr(new Mult(parameters[0], parameters[1]));
                    return Expr(new MultVar(parameters));
                case E_DIV:
                    if (parameters.size() == 2) return Expr(new Div(parameters[0], parameters[1]));
                    return Expr(new DivVar(parameters));
                case E_MODULO:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for modulo");
                    return Expr(new Modulo(parameters[0], parameters[1]));
                case E_LIST:
                    return Expr(new ListFunc(parameters));
                case E_CONS:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for cons");
                    return Expr(new Cons(parameters[0], parameters[1]));
                case E_CAR:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for car");
                    return Expr(new Car(parameters[0]));
                case E_CDR:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for cdr");
                    return Expr(new Cdr(parameters[0]));
                case E_SETCAR:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for set-car!");
                    return Expr(new SetCar(parameters[0], parameters[1]));
                case E_SETCDR:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for set-cdr!");
                    return Expr(new SetCdr(parameters[0], parameters[1]));
                case E_LT:
                    if (parameters.size() == 2) return Expr(new Less(parameters[0], parameters[1]));
                    return Expr(new LessVar(parameters));
                case E_LE:
                    if (parameters.size() == 2) return Expr(new LessEq(parameters[0], parameters[1]));
                    return Expr(new LessEqVar(parameters));
                case E_EQ:
                    if (parameters.size() == 2) return Expr(new Equal(parameters[0], parameters[1]));
                    return Expr(new EqualVar(parameters));
                case E_GE:
                    if (parameters.size() == 2) return Expr(new GreaterEq(parameters[0], parameters[1]));
                    return Expr(new GreaterEqVar(parameters));
                case E_GT:
                    if (parameters.size() == 2) return Expr(new Greater(parameters[0], parameters[1]));
                    return Expr(new GreaterVar(parameters));
                case E_NOT:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for not");
                    return Expr(new Not(parameters[0]));
                case E_AND:
                    return Expr(new AndVar(parameters));
                case E_OR:
                    return Expr(new OrVar(parameters));
                case E_EQQ:
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for eq?");
                    return Expr(new IsEq(parameters[0], parameters[1]));
                case E_BOOLQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for boolean?");
                    return Expr(new IsBoolean(parameters[0]));
                case E_INTQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for number?");
                    return Expr(new IsFixnum(parameters[0]));
                case E_NULLQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for null?");
                    return Expr(new IsNull(parameters[0]));
                case E_PAIRQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for pair?");
                    return Expr(new IsPair(parameters[0]));
                case E_PROCQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for procedure?");
                    return Expr(new IsProcedure(parameters[0]));
                case E_SYMBOLQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for symbol?");
                    return Expr(new IsSymbol(parameters[0]));
                case E_LISTQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for list?");
                    return Expr(new IsList(parameters[0]));
                case E_STRINGQ:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for string?");
                    return Expr(new IsString(parameters[0]));
                case E_DISPLAY:
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for display");
                    return Expr(new Display(parameters[0]));
                case E_VOID:
                    if (!parameters.empty()) throw RuntimeError("Wrong number of arguments for void");
                    return Expr(new MakeVoid());
                case E_EXIT:
                    if (!parameters.empty()) throw RuntimeError("Wrong number of arguments for exit");
                    return Expr(new Exit());
                default:
                    break;
            }
        }

        if (reserved_words.count(op) != 0) {
            switch (reserved_words[op]) {
                case E_BEGIN: {
                    vector<Expr> es = parseParams(stxs, 1, env);
                    return Expr(new Begin(es));
                }
                case E_QUOTE: {
                    if (stxs.size() != 2) throw RuntimeError("Wrong number of arguments for quote");
                    return Expr(new Quote(stxs[1]));
                }
                case E_IF: {
                    if (stxs.size() != 4) throw RuntimeError("Wrong number of arguments for if");
                    return Expr(new If(stxs[1].parse(env), stxs[2].parse(env), stxs[3].parse(env)));
                }
                case E_COND: {
                    vector<vector<Expr>> clauses;
                    for (size_t i = 1; i < stxs.size(); ++i) {
                        List *cl = dynamic_cast<List*>(stxs[i].get());
                        if (!cl) throw RuntimeError("cond clause must be a list");
                        vector<Expr> parsed;
                        for (auto &sx : cl->stxs) parsed.push_back(sx.parse(env));
                        clauses.push_back(parsed);
                    }
                    return Expr(new Cond(clauses));
                }
                case E_LAMBDA: {
                    if (stxs.size() < 2) throw RuntimeError("lambda expects parameters and body");
                    List *paramList = dynamic_cast<List*>(stxs[1].get());
                    if (!paramList) throw RuntimeError("lambda parameters must be a list");
                    vector<string> params;
                    for (auto &sx : paramList->stxs) {
                        SymbolSyntax *sym = dynamic_cast<SymbolSyntax*>(sx.get());
                        if (!sym) throw RuntimeError("lambda parameters must be symbols");
                        params.push_back(sym->s);
                    }
                    Expr body_expr = stxs[2].parse(env);
                    if (stxs.size() > 3) {
                        vector<Expr> seq = parseParams(stxs, 2, env);
                        body_expr = Expr(new Begin(seq));
                    }
                    return Expr(new Lambda(params, body_expr));
                }
                case E_DEFINE: {
                    if (stxs.size() < 3) throw RuntimeError("define expects two or more arguments");
                    SymbolSyntax *nameSym = dynamic_cast<SymbolSyntax*>(stxs[1].get());
                    if (nameSym) {
                        Expr val_expr = stxs[2].parse(env);
                        if (stxs.size() > 3) {
                            vector<Expr> seq = parseParams(stxs, 2, env);
                            val_expr = Expr(new Begin(seq));
                        }
                        return Expr(new Define(nameSym->s, val_expr));
                    } else {
                        List *fnHead = dynamic_cast<List*>(stxs[1].get());
                        if (!fnHead || fnHead->stxs.empty()) throw RuntimeError("define function form invalid");
                        SymbolSyntax *fname = dynamic_cast<SymbolSyntax*>(fnHead->stxs[0].get());
                        if (!fname) throw RuntimeError("function name must be symbol");
                        vector<string> params;
                        for (size_t i = 1; i < fnHead->stxs.size(); ++i) {
                            SymbolSyntax *sym = dynamic_cast<SymbolSyntax*>(fnHead->stxs[i].get());
                            if (!sym) throw RuntimeError("lambda parameters must be symbols");
                            params.push_back(sym->s);
                        }
                        Expr body_expr = stxs[2].parse(env);
                        if (stxs.size() > 3) { vector<Expr> seq = parseParams(stxs, 2, env); body_expr = Expr(new Begin(seq)); }
                        return Expr(new Define(fname->s, Expr(new Lambda(params, body_expr))));
                    }
                }
                case E_LET: {
                    if (stxs.size() < 3) throw RuntimeError("let expects bindings and body");
                    List *binds = dynamic_cast<List*>(stxs[1].get());
                    if (!binds) throw RuntimeError("let bindings must be a list");
                    vector<pair<string, Expr>> bs;
                    for (auto &sx : binds->stxs) {
                        List *b = dynamic_cast<List*>(sx.get());
                        if (!b || b->stxs.size() != 2) throw RuntimeError("binding must be (name expr)");
                        SymbolSyntax *sym = dynamic_cast<SymbolSyntax*>(b->stxs[0].get());
                        if (!sym) throw RuntimeError("binding name must be symbol");
                        bs.push_back({sym->s, b->stxs[1].parse(env)});
                    }
                    vector<Expr> seq = parseParams(stxs, 2, env);
                    Expr body_expr = seq.size() == 1 ? seq[0] : Expr(new Begin(seq));
                    return Expr(new Let(bs, body_expr));
                }
                case E_LETREC: {
                    if (stxs.size() < 3) throw RuntimeError("letrec expects bindings and body");
                    List *binds = dynamic_cast<List*>(stxs[1].get());
                    if (!binds) throw RuntimeError("letrec bindings must be a list");
                    vector<pair<string, Expr>> bs;
                    for (auto &sx : binds->stxs) {
                        List *b = dynamic_cast<List*>(sx.get());
                        if (!b || b->stxs.size() != 2) throw RuntimeError("binding must be (name expr)");
                        SymbolSyntax *sym = dynamic_cast<SymbolSyntax*>(b->stxs[0].get());
                        if (!sym) throw RuntimeError("binding name must be symbol");
                        bs.push_back({sym->s, b->stxs[1].parse(env)});
                    }
                    vector<Expr> seq = parseParams(stxs, 2, env);
                    Expr body_expr = seq.size() == 1 ? seq[0] : Expr(new Begin(seq));
                    return Expr(new Letrec(bs, body_expr));
                }
                case E_SET: {
                    if (stxs.size() != 3) throw RuntimeError("set! expects exactly 2 arguments");
                    SymbolSyntax *sym = dynamic_cast<SymbolSyntax*>(stxs[1].get());
                    if (!sym) throw RuntimeError("set! target must be a symbol");
                    return Expr(new Set(sym->s, stxs[2].parse(env)));
                }
                default:
                    throw RuntimeError("Unknown reserved word: " + op);
            }
        }

        vector<Expr> args = parseParams(stxs, 1, env);
        return Expr(new Apply(Expr(new Var(op)), args));
    }
}

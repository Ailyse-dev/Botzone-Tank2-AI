// Lightweight header-only JsonCpp-compatible implementation for Botzone local compilation & debugging
#ifndef JSONCPP_JSON_H_INCLUDED
#define JSONCPP_JSON_H_INCLUDED

#include <string>
#include <vector>
#include <map>
#include <sstream>
#include <cctype>
#include <cstdlib>

namespace Json
{
    enum ValueType
    {
        nullValue = 0,
        intValue,
        uintValue,
        realValue,
        stringValue,
        booleanValue,
        arrayValue,
        objectValue
    };

    typedef unsigned int ArrayIndex;

    class Value
    {
    public:
        ValueType type_;
        long long intVal_;
        double realVal_;
        bool boolVal_;
        std::string strVal_;
        std::vector<Value> arrVal_;
        std::map<std::string, Value> objVal_;

        Value(ValueType type = nullValue)
            : type_(type), intVal_(0), realVal_(0.0), boolVal_(false) {}

        Value(int v)
            : type_(intValue), intVal_(v), realVal_(v), boolVal_(v != 0) {}

        Value(unsigned int v)
            : type_(uintValue), intVal_(v), realVal_(v), boolVal_(v != 0) {}

        Value(long long v)
            : type_(intValue), intVal_(v), realVal_((double)v), boolVal_(v != 0) {}

        Value(double v)
            : type_(realValue), intVal_((long long)v), realVal_(v), boolVal_(v != 0.0) {}

        Value(bool v)
            : type_(booleanValue), intVal_(v ? 1 : 0), realVal_(v ? 1.0 : 0.0), boolVal_(v) {}

        Value(const char* v)
            : type_(stringValue), intVal_(0), realVal_(0.0), boolVal_(false), strVal_(v ? v : "") {}

        Value(const std::string& v)
            : type_(stringValue), intVal_(0), realVal_(0.0), boolVal_(false), strVal_(v) {}

        bool isNull() const { return type_ == nullValue; }
        bool isBool() const { return type_ == booleanValue; }
        bool isInt() const { return type_ == intValue || type_ == uintValue; }
        bool isUInt() const { return type_ == uintValue || (type_ == intValue && intVal_ >= 0); }
        bool isIntegral() const { return type_ == intValue || type_ == uintValue || type_ == booleanValue; }
        bool isDouble() const { return type_ == realValue || isIntegral(); }
        bool isNumeric() const { return isDouble(); }
        bool isString() const { return type_ == stringValue; }
        bool isArray() const { return type_ == arrayValue; }
        bool isObject() const { return type_ == objectValue; }

        int asInt() const
        {
            if (type_ == intValue || type_ == uintValue) return (int)intVal_;
            if (type_ == realValue) return (int)realVal_;
            if (type_ == booleanValue) return boolVal_ ? 1 : 0;
            if (type_ == stringValue) return std::atoi(strVal_.c_str());
            return 0;
        }

        unsigned int asUInt() const { return (unsigned int)asInt(); }
        long long asInt64() const { return intVal_; }
        double asDouble() const
        {
            if (type_ == realValue) return realVal_;
            if (type_ == intValue || type_ == uintValue) return (double)intVal_;
            if (type_ == booleanValue) return boolVal_ ? 1.0 : 0.0;
            if (type_ == stringValue) return std::atof(strVal_.c_str());
            return 0.0;
        }
        bool asBool() const
        {
            if (type_ == booleanValue) return boolVal_;
            if (type_ == intValue || type_ == uintValue) return intVal_ != 0;
            if (type_ == realValue) return realVal_ != 0.0;
            if (type_ == stringValue) return !strVal_.empty();
            return false;
        }
        std::string asString() const
        {
            if (type_ == stringValue) return strVal_;
            if (type_ == intValue || type_ == uintValue) return std::to_string(intVal_);
            if (type_ == booleanValue) return boolVal_ ? "true" : "false";
            return "";
        }

        ArrayIndex size() const
        {
            if (type_ == arrayValue) return (ArrayIndex)arrVal_.size();
            if (type_ == objectValue) return (ArrayIndex)objVal_.size();
            return 0;
        }

        bool empty() const { return size() == 0; }
        void clear()
        {
            arrVal_.clear();
            objVal_.clear();
        }
        void resize(ArrayIndex newSize)
        {
            if (type_ == nullValue) type_ = arrayValue;
            if (type_ == arrayValue) arrVal_.resize(newSize);
        }

        Value& operator[](ArrayIndex index)
        {
            if (type_ == nullValue) type_ = arrayValue;
            if (index >= arrVal_.size()) arrVal_.resize(index + 1);
            return arrVal_[index];
        }

        Value& operator[](int index)
        {
            return (*this)[(ArrayIndex)(index < 0 ? 0 : index)];
        }

        Value& operator[](size_t index)
        {
            return (*this)[(ArrayIndex)index];
        }

        const Value& operator[](ArrayIndex index) const
        {
            static const Value nullSingleton;
            if (type_ == arrayValue && index < arrVal_.size()) return arrVal_[index];
            return nullSingleton;
        }

        const Value& operator[](int index) const
        {
            return (*this)[(ArrayIndex)(index < 0 ? 0 : index)];
        }

        const Value& operator[](size_t index) const
        {
            return (*this)[(ArrayIndex)index];
        }

        Value& operator[](const std::string& key)
        {
            if (type_ == nullValue) type_ = objectValue;
            return objVal_[key];
        }

        Value& operator[](const char* key)
        {
            return (*this)[std::string(key ? key : "")];
        }

        const Value& operator[](const std::string& key) const
        {
            static const Value nullSingleton;
            if (type_ == objectValue)
            {
                auto it = objVal_.find(key);
                if (it != objVal_.end()) return it->second;
            }
            return nullSingleton;
        }

        const Value& operator[](const char* key) const
        {
            return (*this)[std::string(key ? key : "")];
        }

        Value& append(const Value& value)
        {
            if (type_ == nullValue) type_ = arrayValue;
            arrVal_.push_back(value);
            return arrVal_.back();
        }

        bool isMember(const std::string& key) const
        {
            return type_ == objectValue && objVal_.find(key) != objVal_.end();
        }
    };

    namespace Detail
    {
        inline std::string escapeString(const std::string& s)
        {
            std::string out = "\"";
            for (char c : s)
            {
                switch (c)
                {
                case '\"': out += "\\\""; break;
                case '\\': out += "\\\\"; break;
                case '\b': out += "\\b"; break;
                case '\f': out += "\\f"; break;
                case '\n': out += "\\n"; break;
                case '\r': out += "\\r"; break;
                case '\t': out += "\\t"; break;
                default: out += c; break;
                }
            }
            out += "\"";
            return out;
        }

        inline std::string serializeFast(const Value& v)
        {
            switch (v.type_)
            {
            case nullValue: return "null";
            case intValue:
            case uintValue: return std::to_string(v.intVal_);
            case realValue:
            {
                std::ostringstream oss;
                oss << v.realVal_;
                return oss.str();
            }
            case booleanValue: return v.boolVal_ ? "true" : "false";
            case stringValue: return escapeString(v.strVal_);
            case arrayValue:
            {
                std::string out = "[";
                for (size_t i = 0; i < v.arrVal_.size(); ++i)
                {
                    if (i > 0) out += ",";
                    out += serializeFast(v.arrVal_[i]);
                }
                out += "]";
                return out;
            }
            case objectValue:
            {
                std::string out = "{";
                bool first = true;
                for (auto it = v.objVal_.begin(); it != v.objVal_.end(); ++it)
                {
                    if (!first) out += ",";
                    first = false;
                    out += escapeString(it->first) + ":" + serializeFast(it->second);
                }
                out += "}";
                return out;
            }
            }
            return "null";
        }

        class Parser
        {
            const std::string& s_;
            size_t pos_;

            void skipSpaces()
            {
                while (pos_ < s_.size() && std::isspace((unsigned char)s_[pos_])) pos_++;
            }

            bool parseString(std::string& out)
            {
                skipSpaces();
                if (pos_ >= s_.size() || s_[pos_] != '\"') return false;
                pos_++;
                out.clear();
                while (pos_ < s_.size())
                {
                    char c = s_[pos_++];
                    if (c == '\"') return true;
                    if (c == '\\' && pos_ < s_.size())
                    {
                        char esc = s_[pos_++];
                        switch (esc)
                        {
                        case '\"': out += '\"'; break;
                        case '\\': out += '\\'; break;
                        case '/': out += '/'; break;
                        case 'b': out += '\b'; break;
                        case 'f': out += '\f'; break;
                        case 'n': out += '\n'; break;
                        case 'r': out += '\r'; break;
                        case 't': out += '\t'; break;
                        default: out += esc; break;
                        }
                    }
                    else
                    {
                        out += c;
                    }
                }
                return false;
            }

        public:
            Parser(const std::string& s) : s_(s), pos_(0) {}

            bool parseValue(Value& out)
            {
                skipSpaces();
                if (pos_ >= s_.size()) return false;
                char c = s_[pos_];
                if (c == '{')
                {
                    out = Value(objectValue);
                    pos_++;
                    skipSpaces();
                    if (pos_ < s_.size() && s_[pos_] == '}') { pos_++; return true; }
                    while (pos_ < s_.size())
                    {
                        std::string key;
                        if (!parseString(key)) return false;
                        skipSpaces();
                        if (pos_ >= s_.size() || s_[pos_] != ':') return false;
                        pos_++;
                        Value val;
                        if (!parseValue(val)) return false;
                        out.objVal_[key] = val;
                        skipSpaces();
                        if (pos_ < s_.size() && s_[pos_] == ',') { pos_++; continue; }
                        if (pos_ < s_.size() && s_[pos_] == '}') { pos_++; return true; }
                        return false;
                    }
                    return false;
                }
                else if (c == '[')
                {
                    out = Value(arrayValue);
                    pos_++;
                    skipSpaces();
                    if (pos_ < s_.size() && s_[pos_] == ']') { pos_++; return true; }
                    while (pos_ < s_.size())
                    {
                        Value val;
                        if (!parseValue(val)) return false;
                        out.arrVal_.push_back(val);
                        skipSpaces();
                        if (pos_ < s_.size() && s_[pos_] == ',') { pos_++; continue; }
                        if (pos_ < s_.size() && s_[pos_] == ']') { pos_++; return true; }
                        return false;
                    }
                    return false;
                }
                else if (c == '\"')
                {
                    std::string str;
                    if (!parseString(str)) return false;
                    out = Value(str);
                    return true;
                }
                else if (c == 't' && s_.compare(pos_, 4, "true") == 0)
                {
                    pos_ += 4;
                    out = Value(true);
                    return true;
                }
                else if (c == 'f' && s_.compare(pos_, 5, "false") == 0)
                {
                    pos_ += 5;
                    out = Value(false);
                    return true;
                }
                else if (c == 'n' && s_.compare(pos_, 4, "null") == 0)
                {
                    pos_ += 4;
                    out = Value(nullValue);
                    return true;
                }
                else if (c == '-' || std::isdigit((unsigned char)c))
                {
                    size_t start = pos_;
                    bool isFloat = false;
                    if (s_[pos_] == '-') pos_++;
                    while (pos_ < s_.size() && std::isdigit((unsigned char)s_[pos_])) pos_++;
                    if (pos_ < s_.size() && s_[pos_] == '.')
                    {
                        isFloat = true;
                        pos_++;
                        while (pos_ < s_.size() && std::isdigit((unsigned char)s_[pos_])) pos_++;
                    }
                    if (pos_ < s_.size() && (s_[pos_] == 'e' || s_[pos_] == 'E'))
                    {
                        isFloat = true;
                        pos_++;
                        if (pos_ < s_.size() && (s_[pos_] == '+' || s_[pos_] == '-')) pos_++;
                        while (pos_ < s_.size() && std::isdigit((unsigned char)s_[pos_])) pos_++;
                    }
                    std::string numStr = s_.substr(start, pos_ - start);
                    if (isFloat)
                        out = Value(std::atof(numStr.c_str()));
                    else
                        out = Value(std::atoll(numStr.c_str()));
                    return true;
                }
                return false;
            }
        };
    }

    class Reader
    {
    public:
        bool parse(const std::string& document, Value& root, bool /*collectComments*/ = true)
        {
            Detail::Parser p(document);
            return p.parseValue(root);
        }
    };

    class FastWriter
    {
    public:
        std::string write(const Value& root)
        {
            return Detail::serializeFast(root) + "\n";
        }
    };

    class StyledWriter
    {
    public:
        std::string write(const Value& root)
        {
            return Detail::serializeFast(root) + "\n";
        }
    };
}

#endif // JSONCPP_JSON_H_INCLUDED
